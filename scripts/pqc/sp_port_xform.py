"""Shared-sponge port option of the unit generators (notes/pqc/shared-sponge.md).
port_transform(text, unit, out): rewrites the text a unit generator produced for the private sponge
(IP.PQC.SpongeHW.spongeHW) into the port form: the unit takes the arbiter's response (four signals), calls
IP.PQC.SpPort.spClient instead of the sponge and returns its request signals as the extra flat outputs spReq, spDs, spLen, spInValid, spInByte, spInLast.
Used as `gen_X_hw.py --port > IP/PQC/XHWPort.lean`; without the option the generators are unchanged."""
import re

def port_transform(text, mod, fn, out, gen):
    """mod: 'DigestHW', fn: 'digestHW', out: 'DigestOut', gen: 'gen_digest_hw.py'."""
    def rep(a, b, n=1):
        nonlocal text
        assert text.count(a) == n, (a, text.count(a))
        text = text.replace(a, b)
    k = text.index(f"scripts/pqc/{gen}")
    text = text[:k] + f"scripts/pqc/{gen} --port (the sponge replaced by the shared-sponge port, notes/pqc/shared-sponge.md)" + text[k + len(f"scripts/pqc/{gen}"):]
    rep("import IP.PQC.SpongeHW\n", "import IP.PQC.SpPort\n")
    rep(f"namespace Sparkle.IP.PQC.{mod}\n", f"namespace Sparkle.IP.PQC.{mod}Port\n")
    rep(f"end Sparkle.IP.PQC.{mod}", f"end Sparkle.IP.PQC.{mod}Port")
    rep(f"def {fn} {{dom", f"def {fn}Port {{dom")
    rep(f"\n\ninstance {{dom : DomainConfig}} : Sparkle.Core.HasDomain ({out} dom) dom",
        "\n  spReq : Signal dom Bool\n  spDs : Signal dom (BitVec 8)\n  spLen : Signal dom (BitVec 16)\n  spInValid : Signal dom Bool\n  spInByte : Signal dom (BitVec 8)\n  spInLast : Signal dom Bool"+f"\n\ninstance {{dom : DomainConfig}} : Sparkle.Core.HasDomain ({out} dom) dom")
    rep(f" : {out} dom :=\n  circuit do", f" (spInReady : Signal dom Bool) (spOutValid : Signal dom Bool) (spOutByte : Signal dom (BitVec 8)) (spDone : Signal dom Bool) : {out} dom :=\n  circuit do")
    rep(f" }} : {out} dom)", f"\n            , spReq := sp.req, spDs := sp.ds, spLen := sp.outLen, spInValid := sp.inValid, spInByte := sp.inByte, spInLast := sp.inLast }} : {out} dom)")
    pat = re.compile(r"let sp := Sparkle\.IP\.PQC\.SpongeHW\.spongeHW (.*) \(Signal\.pure true : Signal dom Bool\)\n")
    ms = pat.findall(text)
    assert len(ms) == 1
    text = pat.sub(lambda m: f"let sp := Sparkle.IP.PQC.SpPort.spClient {m.group(1)} spInReady spOutValid spOutByte spDone\n", text)
    assert "SpongeHW" not in text.replace("SpongeHW`", ""), "private sponge left"
    return text


# ---------------------------------------------------------------------------------------------------------------
# The arbiter and the shared sponge, as text for a `circuit do` body (used by the signer top and by the arbiter test
# harness, so both contain the same arbiter). Clients are numbered 0 .. n-1; fixed priority, lowest first.
# ---------------------------------------------------------------------------------------------------------------
def _tw(n):          # owner register width
    return max(1, (n - 1).bit_length())

def _and(*c):
    r = c[0]
    for x in c[1:]: r = f"({r} &&& {x} : Signal dom Bool)"
    return r

def _or(*c):
    r = c[0]
    for x in c[1:]: r = f"({r} ||| {x} : Signal dom Bool)"
    return r

def _mux(c, a, b, t): return f"(Signal.mux {c} {a} {b} : {t})"

T = "(Signal.pure true : Signal dom Bool)"
F = "(Signal.pure false : Signal dom Bool)"

def arb_regs(n):
    return [("aActR", 0), ("aOwnR", _tw(n)), ("aStR", 0), ("aStdR", 0), ("aDsR", 8), ("aLenR", 16),
            ("aBufV", 0), ("aBufB", 8), ("aBufL", 0), ("aEndR", 0)]

def arb_head(n, names, flip=None):
    """The shared narrow sponge and the per-client gated responses: lets rdy<name>, ov<name>, dn<name>, and the
    response byte `shByte` (`flip`: an optional Bool expression that inverts bit 0 of the response byte, test only)."""
    tw = _tw(n)
    o = []
    o.append("    let shSp := Sparkle.IP.PQC.SpongeHWNarrow.spongeHWNarrow (aStR : Signal dom Bool) (aDsR : Signal dom (BitVec 8)) (aLenR : Signal dom (BitVec 16)) (aBufV : Signal dom Bool) (aBufB : Signal dom (BitVec 8)) (aBufL : Signal dom Bool) " + T)
    o.append("    let shRdy := ((~~~(aBufV : Signal dom Bool) : Signal dom Bool) ||| shSp.inReady : Signal dom Bool)")
    if flip is None:
        o.append("    let shByte := shSp.outByte")
    else:
        o.append(f"    let shByte := (Signal.mux {flip} (shSp.outByte ^^^ (Signal.pure 1#8 : Signal dom (BitVec 8)) : Signal dom (BitVec 8)) shSp.outByte : Signal dom (BitVec 8))")
    for i, u in enumerate(names):
        o.append(f"    let own{u} := ((aActR : Signal dom Bool) &&& ((aOwnR : Signal dom (BitVec {tw})) === ({i}#{tw} : BitVec {tw}) : Signal dom Bool) : Signal dom Bool)")
        o.append(f"    let rdy{u} := {_and(f'own{u}', '(aStdR : Signal dom Bool)', '(~~~(aEndR : Signal dom Bool) : Signal dom Bool)', 'shRdy')}")
        o.append(f"    let ov{u} := {_and(f'own{u}', 'shSp.outValid')}")
        o.append(f"    let dn{u} := {_and(f'own{u}', 'shSp.done')}")
    return o

def arb_tail(n, names, cl, ignoreAct=None):
    """Register assignments. cl[i] = dict(req, ds, len, inValid, inByte, inLast): Lean expressions of client i.
    `ignoreAct`: an optional Bool expression; when high a grant is also given while a request is in flight (test only)."""
    tw = _tw(n)
    o = []
    free = NOT_act = "(~~~(aActR : Signal dom Bool) : Signal dom Bool)"
    if ignoreAct is not None: free = _or(NOT_act, ignoreAct)
    o.append(f"    let canGrant := {_and(free, _or(*[c['req'] for c in cl]))}")
    # priority select: the lowest requesting client
    sel, selDs, selLen = f"(Signal.pure {n-1}#{tw} : Signal dom (BitVec {tw}))", cl[-1]['ds'], cl[-1]['len']
    for i in range(n - 2, -1, -1):
        sel = _mux(cl[i]['req'], f"(Signal.pure {i}#{tw} : Signal dom (BitVec {tw}))", sel, f"Signal dom (BitVec {tw})")
        selDs = _mux(cl[i]['req'], cl[i]['ds'], selDs, "Signal dom (BitVec 8)")
        selLen = _mux(cl[i]['req'], cl[i]['len'], selLen, "Signal dom (BitVec 16)")
    o.append(f"    let selIdx := {sel}")
    o.append(f"    let selDs := {selDs}")
    o.append(f"    let selLen := {selLen}")
    o.append("    aActR <~ " + _mux('canGrant', T, _mux('shSp.done', F, '(aActR : Signal dom Bool)', "Signal dom Bool"), "Signal dom Bool"))
    o.append("    aOwnR <~ " + _mux('canGrant', 'selIdx', f"(aOwnR : Signal dom (BitVec {tw}))", f"Signal dom (BitVec {tw})"))
    o.append("    aStR <~ canGrant")
    o.append("    aStdR <~ " + _mux('(aStR : Signal dom Bool)', T, _mux('shSp.done', F, '(aStdR : Signal dom Bool)', "Signal dom Bool"), "Signal dom Bool"))
    o.append("    aDsR <~ " + _mux('canGrant', 'selDs', '(aDsR : Signal dom (BitVec 8))', "Signal dom (BitVec 8)"))
    o.append("    aLenR <~ " + _mux('canGrant', 'selLen', '(aLenR : Signal dom (BitVec 16))', "Signal dom (BitVec 16)"))
    for u, c in zip(names, cl):
        o.append(f"    let push{u} := {_and(f'own{u}', c['inValid'])}")
    o.append(f"    let pushV := {_and(_or(*[f'push{u}' for u in names]), '(aStdR : Signal dom Bool)', '(~~~(aEndR : Signal dom Bool) : Signal dom Bool)', 'shRdy')}")
    byt, lst = cl[-1]['inByte'], cl[-1]['inLast']
    for i in range(n - 2, -1, -1):
        byt = _mux(f"own{names[i]}", cl[i]['inByte'], byt, "Signal dom (BitVec 8)")
        lst = _mux(f"own{names[i]}", cl[i]['inLast'], lst, "Signal dom Bool")
    o.append("    aBufV <~ " + _mux('pushV', T, _and('(aBufV : Signal dom Bool)', '(~~~shSp.inReady : Signal dom Bool)'), "Signal dom Bool"))
    o.append("    aBufB <~ " + _mux('pushV', byt, '(aBufB : Signal dom (BitVec 8))', "Signal dom (BitVec 8)"))
    o.append("    aEndR <~ " + _mux('canGrant', F, _mux(_and('pushV', lst), T, '(aEndR : Signal dom Bool)', "Signal dom Bool"), "Signal dom Bool"))
    o.append("    aBufL <~ " + _mux('pushV', lst, '(aBufL : Signal dom Bool)', "Signal dom Bool"))
    return o
