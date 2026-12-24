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
