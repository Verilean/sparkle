# YOLOv8n-WorldV2: Object Detection Accelerator
## YOLOv8n-WorldV2: Open-Vocabulary Object Detection Accelerator

A **complete YOLOv8n-WorldV2 inference accelerator** — all 15 modules synthesize to Verilog from the same Lean 4 Signal DSL. INT4 weights / INT8 activations with pre-computed CLIP text embeddings for open-vocabulary detection.

### Architecture

```
160x160x3 RGB ──► Backbone (5 stages) ──► Neck (FPN+PAN) ──► Head (3 scales) ──► Detections
                     │                        │                    │
                     ├─ Conv 3x3 stem         ├─ Upsample 2x      ├─ Bbox regression
                     ├─ C2f blocks            ├─ Concat            ├─ Classification
                     └─ SPPF                  └─ C2f               └─ CLIP text dot product
```

**Key specs:**
- **Input**: 160x160x3 RGB (INT8 quantized)
- **Quantization**: INT4 weights (packed 2 per byte) / INT8 activations / INT32 accumulators
- **Backbone**: 5 stages — Conv stem → 4x (Conv stride-2 + C2f) + SPPF, producing P3/P4/P5
- **Neck**: FPN top-down (P5→P4→P3) + PAN bottom-up (N3→N4'→N5')
- **Head**: Decoupled detection at 3 scales with CLIP text embedding dot product
- **All 15 modules synthesize** to SystemVerilog via `#synthesizeVerilog`

### Module Hierarchy (15 synthesizable modules)

| Module | Description | Key technique |
|--------|-------------|---------------|
| `dequantPacked` | INT4→INT8 sign extension | MSB check + bit concat |
| `requantize` | INT32→INT8 multiply-shift-clamp | `BitVec.slt` + `ashr` |
| `relu` | ReLU activation | MSB extraction |
| `siluLut` | SiLU via 256-entry ROM LUT | `lutMuxTree` |
| `conv2DEngine` | Sequential MAC engine | `Signal.loop` FSM |
| `lineBuffer3x3` | 3-row sliding window | `Signal.memory` |
| `maxPool2x2` | 2x2 signed max pooling | `BitVec.slt` |
| `upsample2x` | 2x nearest-neighbor | Counter FSM |
| `convBnSiLU` | Fused Conv+BN+SiLU | Composes primitives |
| `bottleneckController` | 1x1→3x3 + residual | FSM sequencer |
| `c2fController` | Cross Stage Partial | N-bottleneck loop |
| `sppfController` | Spatial Pyramid Pooling | 3-pass max pool |
| `backboneController` | 5-stage backbone FSM | Stage sequencer |
| `neckController` | FPN+PAN sequencer | Bidirectional path |
| `headController` | 3-scale detection head | Scale/branch FSM |
| `yolov8nTop` | Full SoC top-level | Master controller |
| `dotProductEngine` | INT8 dot product for CLIP | MAC accumulator |

### Golden Value Validation

Golden values extracted from real YOLOv8s-WorldV2 model (ultralytics) with INT4/INT8 quantization:

```
--- YOLOv8 Golden Value Validation ---
  [PASS] Golden value files exist (weights, biases, activations, input image)
  [PASS] INT4 weight dequantization preserves signed values
  [PASS] Cosine self-similarity = 1.0
  [PASS] Layer weight diversity check
  9/9 golden value tests pass
```

```python
# Generate golden values from Python
python scripts/yolo_golden_gen.py
# Produces 207 weight files + 68 activation files (9.8MB)
```

---

### What the tests check, and what is not done

The phase plan and TODO pages were folded into this section (they listed paths under
`Examples/YOLOv8/` that moved to `IP/YOLOv8/`).

**Checked:**
- `Tests/YOLOv8/TestBottleneck`, `TestC2f`, `TestBackbone`, `TestNeck`, `TestHead`: the controller
  FSMs' state sequencing (for example `IDLE → CONV1 → CONV2 → DONE`), with fixed stand-in results,
  not the arithmetic of real layers.
- `Tests/YOLOv8/TestEndToEnd`: the golden data pipeline: the golden files load, and the software
  model's arithmetic (`macOp`, `requantizeOp`) and layer diversity. It does not run the hardware and
  does not measure detection accuracy.
- The golden value checks shown above, and Verilog synthesis of the 15 modules.

**Not done** (targets of the old plan, still open):
- numerical agreement of block outputs with the float model (the plan's cosine similarity ≥ 0.999 per
  block and ≥ 0.99 per stage);
- end-to-end detection quality against the float model (the plan's mAP within 10 %);
- per-layer weight ROMs: no IP module stores weights in a ROM. The only `Signal.memoryWithInit`
  ROM is the test helper `makeROM` (`Tests/YOLOv8/WeightROM.lean`); `IP/YOLOv8/TextEmbedding.lean`
  mentions it only in its header comment and takes its vectors as inputs (`vecA`/`vecB` into the dot
  product engine);
- a double-buffered (ping-pong) activation memory in the datapath: `IP/YOLOv8/ActivationBuffer.lean`
  is a standalone module and is not imported or instantiated by the backbone, neck or top. Those
  only carry a `bufferSel` control signal.
