"""P / S byte memory of the sponge-feeding units (notes/pqc/shared-sponge.md section 12).
The units WotsHW, WotsSignHW, ForsSignHW (a 52-byte P || S load chain: P first, 20 bytes, then S, 32 bytes) and KeygenHW (S only, 32 bytes) keep P
and S as 160- and 256-bit rotating registers that the byte feeder reads at the top byte (`rotl8` per accepted byte, full turns only).
Here the bytes live in one byte memory (read-old, one cycle latency): a load writes at a ring pointer (52 or 32 bytes), each region (P, S) is a ring
with its own pointer, and the read address is the NEXT pointer of the NEXT source (`srcN`, predicted from registers and the sponge's `inReady`
input, never from a unit output), so the read data is the byte the shift register would show at the top. A load resets the region
pointers: the loads are complete loads (52 or 32 bytes) as the top and the tests do.
Used by gen_wots_hw.py, gen_wots_sign_hw.py, gen_fors_sign_hw.py (--psmem) and gen_keygen_hw.py (--smem); all need --port."""

def B(n): return f"Signal dom (BitVec {n})"
def K(w, v): return f"(Signal.pure {v}#{w} : {B(w)})"
def EQ(x, w, v): return f"({x} === ({v}#{w} : BitVec {w}) : Signal dom Bool)"
def AND(*c):
    r = c[0]
    for x in c[1:]: r = f"({r} &&& {x} : Signal dom Bool)"
    return r
def OR(*c):
    r = c[0]
    for x in c[1:]: r = f"({r} ||| {x} : Signal dom Bool)"
    return r
def MUX(c, a, b, w): return f"(Signal.mux {c} {a} {b} : {B(w)})"
def SL(x, lo, n): return f"({x}.map (fun v => BitVec.extractLsb' {lo} {n} v) : {B(n)})"
def ADDC(a, w, c): return f"({a} + {K(w, c)} : {B(w)})"
def CAT(a, wa, b, wb): return f"(({a} ++ {b}) : {B(wa+wb)})"
def wrap(pt, n, wd): return MUX(EQ(pt, wd, n - 1), K(wd, 0), ADDC(pt, wd, 1), wd)

def regs(psmode):
    """extra register list entries (name, width)."""
    return [("wpR", 7), ("pPR", 5), ("pSR", 5)] if psmode else [("wpR", 7), ("pSR", 5)]

def block(psmode):
    """lines (before `theByte`) and the register updates (after). psmode: True = P || S (52 bytes), False = S only (32 bytes).
    Uses the unit's lets/regs: opRunR, isHash, freshEff, remR, launchR, srcR, dSrc, isIDLE, `loadEn`, `loadData`, parameter spInReady."""
    pre = []
    ld = AND('isIDLE', 'loadEn')
    pre.append(f"    let accM := {AND('(opRunR : Signal dom Bool)', 'isHash', 'freshEff', 'spInReady')}")
    pre.append(f"    let segEndM := {AND('accM', EQ('(remR : ' + B(10) + ')', 10, 1))}")
    pre.append(f"    let srcN := {MUX(OR('(launchR : Signal dom Bool)', 'segEndM'), 'dSrc', '(srcR : ' + B(3) + ')', 3)}")
    sInc = AND('accM', EQ('(srcR : ' + B(3) + ')', 3, 4))
    # S only (32-byte ring written by the load): after a load the oldest byte is at the write pointer's NEXT value, exactly as the shift register
    # for any number of loaded bytes. P || S (52 bytes): complete loads only, the region pointers restart at 0.
    sOnLd = K(5, 0) if psmode else f"((wpR : {B(7)}).map (fun v => BitVec.extractLsb' 0 5 v) + {K(5, 1)} : {B(5)})"
    pre.append(f"    let sN := {MUX(ld, sOnLd, MUX(sInc, wrap('(pSR : ' + B(5) + ')', 32, 5), '(pSR : ' + B(5) + ')', 5), 5)}")
    if psmode:
        pInc = AND('accM', EQ('(srcR : ' + B(3) + ')', 3, 3))
        pre.append(f"    let pN := {MUX(ld, K(5, 0), MUX(pInc, wrap('(pPR : ' + B(5) + ')', 20, 5), '(pPR : ' + B(5) + ')', 5), 5)}")
        ra = MUX(EQ('srcN', 3, 3), CAT(K(2, 0), 2, 'pN', 5), ADDC(CAT(K(2, 0), 2, 'sN', 5), 7, 20), 7)
        wr = 52
    else:
        ra = CAT(K(2, 0), 2, 'sN', 5)
        wr = 32
    pre.append(f"    let psMem := Signal.memory (wpR : {B(7)}) loadData {ld} {ra}")
    post = []
    post.append(f"    wpR <~ {MUX(ld, wrap('(wpR : ' + B(7) + ')', wr, 7), '(wpR : ' + B(7) + ')', 7)}")
    if psmode: post.append("    pPR <~ pN")
    post.append("    pSR <~ sN")
    return pre, post
