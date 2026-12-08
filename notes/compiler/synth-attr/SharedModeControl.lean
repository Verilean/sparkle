import Tests.Compiler.SynthAttrTest
open Lean Meta
-- Old code (68debd8d): the mode is a process-wide IO.Ref. Simulate another
-- synthesis being in vendor mode (flag true) while a generic one runs.
run_meta do
  let top := `Sparkle.Tests.Compiler.SynthAttr.dupTop
  let gen := Sparkle.Backend.Verilog.toVerilogDesignFor .generic
    (← Sparkle.Compiler.Elab.synthesizeHierarchical top)
  Sparkle.Compiler.Elab.sparkleDedupAttrAware.set true
  let genWhileVendor := Sparkle.Backend.Verilog.toVerilogDesignFor .generic
    (← Sparkle.Compiler.Elab.synthesizeHierarchical top)
  Sparkle.Compiler.Elab.sparkleDedupAttrAware.set false
  IO.println s!"CONTROL generic-while-vendor equals generic: {genWhileVendor == gen}"
  IO.println s!"CONTROL arrays generic={(gen.splitOn "[0:3];").length - 1} while-vendor={(genWhileVendor.splitOn "[0:3];").length - 1}"
