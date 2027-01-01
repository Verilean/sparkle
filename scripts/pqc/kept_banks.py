"""The kept memory of the keygen unit as three 16,384 x 8 banks (gen_keygen_hw.py --kept3, notes/pqc/shared-sponge.md):
the text of the three bank memories and the read-side bank select, shared by the keygen generator and by the
bank test (gen_kept_bank_test.py), so the test exercises the same lines."""

def B(n): return f"Signal dom (BitVec {n})"
def K(w, v): return f"(Signal.pure {v}#{w} : {B(w)})"
def EQ(x, w, v): return f"({x} === ({v}#{w} : BitVec {w}) : Signal dom Bool)"
def SL(x, lo, n): return f"({x}.map (fun v => BitVec.extractLsb' {lo} {n} v) : {B(n)})"
def AND(a, b): return f"({a} &&& {b} : Signal dom Bool)"
def MUX(c, a, b, w): return f"(Signal.mux {c} {a} {b} : {B(w)})"

def lines(wptr2, sdata, swen2, addr, bankReg, wbankReg, out="memByte2"):
    """wptr2 / addr: 16-bit address registers; bankReg: a 2-bit register holding addr[15:14] of the previous cycle;
    wbankReg: a 2-bit register holding wptr2[15:14] (loaded with the same next value as wptr2)."""
    o = []
    # the bank compares are on registers: the synthesiser does not take a `.map` slice under `===`
    o.append(f"    let kWA := {SL(wptr2,0,14)}")
    o.append(f"    let kRA := {SL(addr,0,14)}")
    for bk in range(3):
        o.append(f"    let memK{bk} := Signal.memory kWA {sdata} {AND(swen2, EQ(wbankReg, 2, bk))} kRA")
    r = MUX(EQ(bankReg, 2, 1), "memK1", "memK2", 8)
    o.append(f"    let {out} := {MUX(EQ(bankReg, 2, 0), 'memK0', r, 8)}")
    return o

def bank_next(src, w=16):
    """Next value of a bank register: bits [15:14] of the 16-bit address expression `src`. Written as `slice &&& 3`:
    the synthesiser fails on a register whose next state is a bare `.map` slice when the register is compared (`===`)."""
    return f"(({SL(src,14,2)} &&& (Signal.pure 3#2 : {B(2)}) : {B(2)}))"
