/-
  Sequencer configurations whose request addresses come from the GENERATED placement tables (`IP/BitNet/Placement/Table*.lean`;
  `notes/bitnet-tang20k/memmap/memmap.py` stays the only source of the addresses).  The tables hold byte addresses; the weight port
  counts 32-bit words.  `Placed.ofLayerLists` only reads the layer-0 element and the stride; the test checks that the table really is
  uniform in the layers (`placedUniform`) and that every address is divisible by 4.
-/

import IP.BitNet.Seq.Config
import IP.BitNet.Placement.Table
import IP.BitNet.Placement.TableSmall

namespace Sparkle.IP.BitNet.Seq

/-- Build a `Placed` from the table constants (byte addresses). -/
def Placed.ofBytes (gScales finalNorm embed : Nat)
    (scales attnNorm q k v subln o ffnNorm up ffnSubln down kvK kvV : List Nat) (rope ropeRowBytes : Nat := 0) : Placed :=
  { gScales := gScales / 4, finalNorm := finalNorm / 4, embed := embed / 4
    stride := (scales.getD 1 0 - scales.getD 0 0) / 4
    attnNorm := attnNorm.headD 0 / 4, q := q.headD 0 / 4, k := k.headD 0 / 4, v := v.headD 0 / 4, subln := subln.headD 0 / 4
    o := o.headD 0 / 4, ffnNorm := ffnNorm.headD 0 / 4, up := up.headD 0 / 4, ffnSubln := ffnSubln.headD 0 / 4
    down := down.headD 0 / 4, scales := scales.headD 0 / 4,
    kvK := kvK.headD 0 / 4, kvV := kvV.headD 0 / 4, kvStride := (kvK.getD 1 0 - kvK.getD 0 0) / 4, rope := rope / 4, ropeRowW := ropeRowBytes / 4 }

/-- The per-layer address lists of a table, in the order used by `Placed.ofBytes` (layer lists, one per tensor). -/
def smallLists : List (List Nat) :=
  [Placement.TableSmall.layer_scales_addr, Placement.TableSmall.layer_attn_norm_addr, Placement.TableSmall.layer_q_addr,
   Placement.TableSmall.layer_k_addr, Placement.TableSmall.layer_v_addr, Placement.TableSmall.layer_subln_addr,
   Placement.TableSmall.layer_o_addr, Placement.TableSmall.layer_ffn_norm_addr, Placement.TableSmall.layer_up_addr,
   Placement.TableSmall.layer_ffn_subln_addr, Placement.TableSmall.layer_down_addr]
def realLists : List (List Nat) :=
  [Placement.Table.layer_scales_addr, Placement.Table.layer_attn_norm_addr, Placement.Table.layer_q_addr,
   Placement.Table.layer_k_addr, Placement.Table.layer_v_addr, Placement.Table.layer_subln_addr,
   Placement.Table.layer_o_addr, Placement.Table.layer_ffn_norm_addr, Placement.Table.layer_up_addr,
   Placement.Table.layer_ffn_subln_addr, Placement.Table.layer_down_addr]

def smallPlaced : Placed :=
  Placed.ofBytes Placement.TableSmall.global_scales_addr Placement.TableSmall.final_norm_weight_addr Placement.TableSmall.embed_weight_addr
    Placement.TableSmall.layer_scales_addr Placement.TableSmall.layer_attn_norm_addr Placement.TableSmall.layer_q_addr
    Placement.TableSmall.layer_k_addr Placement.TableSmall.layer_v_addr Placement.TableSmall.layer_subln_addr
    Placement.TableSmall.layer_o_addr Placement.TableSmall.layer_ffn_norm_addr Placement.TableSmall.layer_up_addr
    Placement.TableSmall.layer_ffn_subln_addr Placement.TableSmall.layer_down_addr Placement.TableSmall.kv_K_addr Placement.TableSmall.kv_V_addr
    Placement.TableSmall.rope_addr Placement.TableSmall.rope_rowBytes
def realPlaced : Placed :=
  Placed.ofBytes Placement.Table.global_scales_addr Placement.Table.final_norm_weight_addr Placement.Table.embed_weight_addr
    Placement.Table.layer_scales_addr Placement.Table.layer_attn_norm_addr Placement.Table.layer_q_addr
    Placement.Table.layer_k_addr Placement.Table.layer_v_addr Placement.Table.layer_subln_addr
    Placement.Table.layer_o_addr Placement.Table.layer_ffn_norm_addr Placement.Table.layer_up_addr
    Placement.Table.layer_ffn_subln_addr Placement.Table.layer_down_addr Placement.Table.kv_K_addr Placement.Table.kv_V_addr
    Placement.Table.rope_addr Placement.Table.rope_rowBytes

/-- Small synthetic configuration, addresses from the generated small-config table. -/
def smallPlacedCfg : SeqCfg := { smallCfg with placed := some smallPlaced, ropeExt := true }

/-- The same with the KV cache in SDRAM (ctx = the table's 48 positions). -/
def smallKvCfg : SeqCfg := { smallPlacedCfg with MAXPOS := 48, kvExt := true }

/-- The real configuration (fxref `rec_cfg`, d 320 / 8 heads / 8 layers / ffn 1280 / vocab 4096); `maxpos` limits the KV positions
    held in the sequencer's internal cache memories (the internal cache addresses are 16 bit: L * maxpos * D < 65536). -/
def realCfg (maxpos : Nat) : SeqCfg :=
  { D := 320, NH := 8, FFN := 1280, V := 4096, L := 8, MAXPOS := maxpos, epsD := 5369, epsF := 21475, cs := 168416
    placed := some realPlaced, ropeExt := true }

/-- The real configuration with the KV cache in SDRAM: all 256 positions (the table's `kv.L.K/V` arrays), head buffers on chip. -/
def realKvCfg : SeqCfg := { realCfg 256 with kvExt := true }

/-- Layer lists are uniform: all layers have the same stride for every tensor, and equal to the stride of the scale records. -/
def placedUniform (ls : List (List Nat)) (stride : Nat) : Bool :=
  ls.all fun l => l.length ≥ 2 && (List.range (l.length - 1)).all fun i => l.getD (i + 1) 0 - l.getD i 0 == stride * 4

end Sparkle.IP.BitNet.Seq
