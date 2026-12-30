import Tests.Ved.U1OpSurveyCases

/-! # `#ved_u1` by operation: part 0 of the pinned table (`Tests/Ved/U1OpSurvey.lean`) -/

namespace Tests.Ved.U1OpSurveyT0

open Lean Elab Command Term Tests.Ved.U1OpSurveyCases

/--
info: VED U1 SURVEY 0
c_sext1_8 OK
r_sext1_8 OK
c_sext4_8 OK
c_sext8_8 OK
r_sext8_8 OK
c_sext8_32 OK
r_sext8_32 OK
c_sext16_32 OK
r_sext16_32 OK
c_zext1_8 OK
c_zext16_32 OK
r_zext16_32 OK
c_setw32_16 OK
r_setw32_16 OK
c_extract OK
r_extract OK
c_extract1 OK
c_append OK
r_append OK
c_add_sext proof:omega
r_add_sext proof:omega
r_add_sext8 OK
c_sub_sext proof:omega
-/
#guard_msgs in
run_cmd liftTermElabM do logInfo m!"VED U1 SURVEY 0\n{← tableOf (part 0)}"

end Tests.Ved.U1OpSurveyT0
