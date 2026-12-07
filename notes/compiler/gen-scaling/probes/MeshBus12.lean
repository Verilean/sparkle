import Sparkle
import Sparkle.Compiler.Elab

open Sparkle.Core.Domain Sparkle.Core.Signal

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace GenScalingBus12

def peP {dom : DomainConfig} (aIn pIn w : Signal dom (BitVec 32)) : Signal dom (BitVec 32) :=
  Signal.register 0#32 (pIn + aIn * w)

def peA {dom : DomainConfig} (aIn : Signal dom (BitVec 32)) : Signal dom (BitVec 32) :=
  Signal.register 0#32 aIn

def mesh {dom : DomainConfig}
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Signal dom (BitVec 32)) :
    Signal dom (BitVec 4608) :=
  let zero : Signal dom (BitVec 32) := Signal.pure (0#32)
  let a_0_0 := peA a0
  let p_0_0 := peP a0 zero (Signal.pure (1#32))
  let a_0_1 := peA a_0_0
  let p_0_1 := peP a_0_0 zero (Signal.pure (2#32))
  let a_0_2 := peA a_0_1
  let p_0_2 := peP a_0_1 zero (Signal.pure (3#32))
  let a_0_3 := peA a_0_2
  let p_0_3 := peP a_0_2 zero (Signal.pure (4#32))
  let a_0_4 := peA a_0_3
  let p_0_4 := peP a_0_3 zero (Signal.pure (5#32))
  let a_0_5 := peA a_0_4
  let p_0_5 := peP a_0_4 zero (Signal.pure (6#32))
  let a_0_6 := peA a_0_5
  let p_0_6 := peP a_0_5 zero (Signal.pure (7#32))
  let a_0_7 := peA a_0_6
  let p_0_7 := peP a_0_6 zero (Signal.pure (8#32))
  let a_0_8 := peA a_0_7
  let p_0_8 := peP a_0_7 zero (Signal.pure (9#32))
  let a_0_9 := peA a_0_8
  let p_0_9 := peP a_0_8 zero (Signal.pure (10#32))
  let a_0_10 := peA a_0_9
  let p_0_10 := peP a_0_9 zero (Signal.pure (11#32))
  let a_0_11 := peA a_0_10
  let p_0_11 := peP a_0_10 zero (Signal.pure (12#32))
  let a_1_0 := peA a1
  let p_1_0 := peP a1 p_0_0 (Signal.pure (13#32))
  let a_1_1 := peA a_1_0
  let p_1_1 := peP a_1_0 p_0_1 (Signal.pure (14#32))
  let a_1_2 := peA a_1_1
  let p_1_2 := peP a_1_1 p_0_2 (Signal.pure (15#32))
  let a_1_3 := peA a_1_2
  let p_1_3 := peP a_1_2 p_0_3 (Signal.pure (16#32))
  let a_1_4 := peA a_1_3
  let p_1_4 := peP a_1_3 p_0_4 (Signal.pure (17#32))
  let a_1_5 := peA a_1_4
  let p_1_5 := peP a_1_4 p_0_5 (Signal.pure (18#32))
  let a_1_6 := peA a_1_5
  let p_1_6 := peP a_1_5 p_0_6 (Signal.pure (19#32))
  let a_1_7 := peA a_1_6
  let p_1_7 := peP a_1_6 p_0_7 (Signal.pure (20#32))
  let a_1_8 := peA a_1_7
  let p_1_8 := peP a_1_7 p_0_8 (Signal.pure (21#32))
  let a_1_9 := peA a_1_8
  let p_1_9 := peP a_1_8 p_0_9 (Signal.pure (22#32))
  let a_1_10 := peA a_1_9
  let p_1_10 := peP a_1_9 p_0_10 (Signal.pure (23#32))
  let a_1_11 := peA a_1_10
  let p_1_11 := peP a_1_10 p_0_11 (Signal.pure (24#32))
  let a_2_0 := peA a2
  let p_2_0 := peP a2 p_1_0 (Signal.pure (25#32))
  let a_2_1 := peA a_2_0
  let p_2_1 := peP a_2_0 p_1_1 (Signal.pure (26#32))
  let a_2_2 := peA a_2_1
  let p_2_2 := peP a_2_1 p_1_2 (Signal.pure (27#32))
  let a_2_3 := peA a_2_2
  let p_2_3 := peP a_2_2 p_1_3 (Signal.pure (28#32))
  let a_2_4 := peA a_2_3
  let p_2_4 := peP a_2_3 p_1_4 (Signal.pure (29#32))
  let a_2_5 := peA a_2_4
  let p_2_5 := peP a_2_4 p_1_5 (Signal.pure (30#32))
  let a_2_6 := peA a_2_5
  let p_2_6 := peP a_2_5 p_1_6 (Signal.pure (31#32))
  let a_2_7 := peA a_2_6
  let p_2_7 := peP a_2_6 p_1_7 (Signal.pure (32#32))
  let a_2_8 := peA a_2_7
  let p_2_8 := peP a_2_7 p_1_8 (Signal.pure (33#32))
  let a_2_9 := peA a_2_8
  let p_2_9 := peP a_2_8 p_1_9 (Signal.pure (34#32))
  let a_2_10 := peA a_2_9
  let p_2_10 := peP a_2_9 p_1_10 (Signal.pure (35#32))
  let a_2_11 := peA a_2_10
  let p_2_11 := peP a_2_10 p_1_11 (Signal.pure (36#32))
  let a_3_0 := peA a3
  let p_3_0 := peP a3 p_2_0 (Signal.pure (37#32))
  let a_3_1 := peA a_3_0
  let p_3_1 := peP a_3_0 p_2_1 (Signal.pure (38#32))
  let a_3_2 := peA a_3_1
  let p_3_2 := peP a_3_1 p_2_2 (Signal.pure (39#32))
  let a_3_3 := peA a_3_2
  let p_3_3 := peP a_3_2 p_2_3 (Signal.pure (40#32))
  let a_3_4 := peA a_3_3
  let p_3_4 := peP a_3_3 p_2_4 (Signal.pure (41#32))
  let a_3_5 := peA a_3_4
  let p_3_5 := peP a_3_4 p_2_5 (Signal.pure (42#32))
  let a_3_6 := peA a_3_5
  let p_3_6 := peP a_3_5 p_2_6 (Signal.pure (43#32))
  let a_3_7 := peA a_3_6
  let p_3_7 := peP a_3_6 p_2_7 (Signal.pure (44#32))
  let a_3_8 := peA a_3_7
  let p_3_8 := peP a_3_7 p_2_8 (Signal.pure (45#32))
  let a_3_9 := peA a_3_8
  let p_3_9 := peP a_3_8 p_2_9 (Signal.pure (46#32))
  let a_3_10 := peA a_3_9
  let p_3_10 := peP a_3_9 p_2_10 (Signal.pure (47#32))
  let a_3_11 := peA a_3_10
  let p_3_11 := peP a_3_10 p_2_11 (Signal.pure (48#32))
  let a_4_0 := peA a4
  let p_4_0 := peP a4 p_3_0 (Signal.pure (49#32))
  let a_4_1 := peA a_4_0
  let p_4_1 := peP a_4_0 p_3_1 (Signal.pure (50#32))
  let a_4_2 := peA a_4_1
  let p_4_2 := peP a_4_1 p_3_2 (Signal.pure (51#32))
  let a_4_3 := peA a_4_2
  let p_4_3 := peP a_4_2 p_3_3 (Signal.pure (52#32))
  let a_4_4 := peA a_4_3
  let p_4_4 := peP a_4_3 p_3_4 (Signal.pure (53#32))
  let a_4_5 := peA a_4_4
  let p_4_5 := peP a_4_4 p_3_5 (Signal.pure (54#32))
  let a_4_6 := peA a_4_5
  let p_4_6 := peP a_4_5 p_3_6 (Signal.pure (55#32))
  let a_4_7 := peA a_4_6
  let p_4_7 := peP a_4_6 p_3_7 (Signal.pure (56#32))
  let a_4_8 := peA a_4_7
  let p_4_8 := peP a_4_7 p_3_8 (Signal.pure (57#32))
  let a_4_9 := peA a_4_8
  let p_4_9 := peP a_4_8 p_3_9 (Signal.pure (58#32))
  let a_4_10 := peA a_4_9
  let p_4_10 := peP a_4_9 p_3_10 (Signal.pure (59#32))
  let a_4_11 := peA a_4_10
  let p_4_11 := peP a_4_10 p_3_11 (Signal.pure (60#32))
  let a_5_0 := peA a5
  let p_5_0 := peP a5 p_4_0 (Signal.pure (61#32))
  let a_5_1 := peA a_5_0
  let p_5_1 := peP a_5_0 p_4_1 (Signal.pure (62#32))
  let a_5_2 := peA a_5_1
  let p_5_2 := peP a_5_1 p_4_2 (Signal.pure (63#32))
  let a_5_3 := peA a_5_2
  let p_5_3 := peP a_5_2 p_4_3 (Signal.pure (64#32))
  let a_5_4 := peA a_5_3
  let p_5_4 := peP a_5_3 p_4_4 (Signal.pure (65#32))
  let a_5_5 := peA a_5_4
  let p_5_5 := peP a_5_4 p_4_5 (Signal.pure (66#32))
  let a_5_6 := peA a_5_5
  let p_5_6 := peP a_5_5 p_4_6 (Signal.pure (67#32))
  let a_5_7 := peA a_5_6
  let p_5_7 := peP a_5_6 p_4_7 (Signal.pure (68#32))
  let a_5_8 := peA a_5_7
  let p_5_8 := peP a_5_7 p_4_8 (Signal.pure (69#32))
  let a_5_9 := peA a_5_8
  let p_5_9 := peP a_5_8 p_4_9 (Signal.pure (70#32))
  let a_5_10 := peA a_5_9
  let p_5_10 := peP a_5_9 p_4_10 (Signal.pure (71#32))
  let a_5_11 := peA a_5_10
  let p_5_11 := peP a_5_10 p_4_11 (Signal.pure (72#32))
  let a_6_0 := peA a6
  let p_6_0 := peP a6 p_5_0 (Signal.pure (73#32))
  let a_6_1 := peA a_6_0
  let p_6_1 := peP a_6_0 p_5_1 (Signal.pure (74#32))
  let a_6_2 := peA a_6_1
  let p_6_2 := peP a_6_1 p_5_2 (Signal.pure (75#32))
  let a_6_3 := peA a_6_2
  let p_6_3 := peP a_6_2 p_5_3 (Signal.pure (76#32))
  let a_6_4 := peA a_6_3
  let p_6_4 := peP a_6_3 p_5_4 (Signal.pure (77#32))
  let a_6_5 := peA a_6_4
  let p_6_5 := peP a_6_4 p_5_5 (Signal.pure (78#32))
  let a_6_6 := peA a_6_5
  let p_6_6 := peP a_6_5 p_5_6 (Signal.pure (79#32))
  let a_6_7 := peA a_6_6
  let p_6_7 := peP a_6_6 p_5_7 (Signal.pure (80#32))
  let a_6_8 := peA a_6_7
  let p_6_8 := peP a_6_7 p_5_8 (Signal.pure (81#32))
  let a_6_9 := peA a_6_8
  let p_6_9 := peP a_6_8 p_5_9 (Signal.pure (82#32))
  let a_6_10 := peA a_6_9
  let p_6_10 := peP a_6_9 p_5_10 (Signal.pure (83#32))
  let a_6_11 := peA a_6_10
  let p_6_11 := peP a_6_10 p_5_11 (Signal.pure (84#32))
  let a_7_0 := peA a7
  let p_7_0 := peP a7 p_6_0 (Signal.pure (85#32))
  let a_7_1 := peA a_7_0
  let p_7_1 := peP a_7_0 p_6_1 (Signal.pure (86#32))
  let a_7_2 := peA a_7_1
  let p_7_2 := peP a_7_1 p_6_2 (Signal.pure (87#32))
  let a_7_3 := peA a_7_2
  let p_7_3 := peP a_7_2 p_6_3 (Signal.pure (88#32))
  let a_7_4 := peA a_7_3
  let p_7_4 := peP a_7_3 p_6_4 (Signal.pure (89#32))
  let a_7_5 := peA a_7_4
  let p_7_5 := peP a_7_4 p_6_5 (Signal.pure (90#32))
  let a_7_6 := peA a_7_5
  let p_7_6 := peP a_7_5 p_6_6 (Signal.pure (91#32))
  let a_7_7 := peA a_7_6
  let p_7_7 := peP a_7_6 p_6_7 (Signal.pure (92#32))
  let a_7_8 := peA a_7_7
  let p_7_8 := peP a_7_7 p_6_8 (Signal.pure (93#32))
  let a_7_9 := peA a_7_8
  let p_7_9 := peP a_7_8 p_6_9 (Signal.pure (94#32))
  let a_7_10 := peA a_7_9
  let p_7_10 := peP a_7_9 p_6_10 (Signal.pure (95#32))
  let a_7_11 := peA a_7_10
  let p_7_11 := peP a_7_10 p_6_11 (Signal.pure (96#32))
  let a_8_0 := peA a8
  let p_8_0 := peP a8 p_7_0 (Signal.pure (97#32))
  let a_8_1 := peA a_8_0
  let p_8_1 := peP a_8_0 p_7_1 (Signal.pure (98#32))
  let a_8_2 := peA a_8_1
  let p_8_2 := peP a_8_1 p_7_2 (Signal.pure (99#32))
  let a_8_3 := peA a_8_2
  let p_8_3 := peP a_8_2 p_7_3 (Signal.pure (100#32))
  let a_8_4 := peA a_8_3
  let p_8_4 := peP a_8_3 p_7_4 (Signal.pure (101#32))
  let a_8_5 := peA a_8_4
  let p_8_5 := peP a_8_4 p_7_5 (Signal.pure (102#32))
  let a_8_6 := peA a_8_5
  let p_8_6 := peP a_8_5 p_7_6 (Signal.pure (103#32))
  let a_8_7 := peA a_8_6
  let p_8_7 := peP a_8_6 p_7_7 (Signal.pure (104#32))
  let a_8_8 := peA a_8_7
  let p_8_8 := peP a_8_7 p_7_8 (Signal.pure (105#32))
  let a_8_9 := peA a_8_8
  let p_8_9 := peP a_8_8 p_7_9 (Signal.pure (106#32))
  let a_8_10 := peA a_8_9
  let p_8_10 := peP a_8_9 p_7_10 (Signal.pure (107#32))
  let a_8_11 := peA a_8_10
  let p_8_11 := peP a_8_10 p_7_11 (Signal.pure (108#32))
  let a_9_0 := peA a9
  let p_9_0 := peP a9 p_8_0 (Signal.pure (109#32))
  let a_9_1 := peA a_9_0
  let p_9_1 := peP a_9_0 p_8_1 (Signal.pure (110#32))
  let a_9_2 := peA a_9_1
  let p_9_2 := peP a_9_1 p_8_2 (Signal.pure (111#32))
  let a_9_3 := peA a_9_2
  let p_9_3 := peP a_9_2 p_8_3 (Signal.pure (112#32))
  let a_9_4 := peA a_9_3
  let p_9_4 := peP a_9_3 p_8_4 (Signal.pure (113#32))
  let a_9_5 := peA a_9_4
  let p_9_5 := peP a_9_4 p_8_5 (Signal.pure (114#32))
  let a_9_6 := peA a_9_5
  let p_9_6 := peP a_9_5 p_8_6 (Signal.pure (115#32))
  let a_9_7 := peA a_9_6
  let p_9_7 := peP a_9_6 p_8_7 (Signal.pure (116#32))
  let a_9_8 := peA a_9_7
  let p_9_8 := peP a_9_7 p_8_8 (Signal.pure (117#32))
  let a_9_9 := peA a_9_8
  let p_9_9 := peP a_9_8 p_8_9 (Signal.pure (118#32))
  let a_9_10 := peA a_9_9
  let p_9_10 := peP a_9_9 p_8_10 (Signal.pure (119#32))
  let a_9_11 := peA a_9_10
  let p_9_11 := peP a_9_10 p_8_11 (Signal.pure (120#32))
  let a_10_0 := peA a10
  let p_10_0 := peP a10 p_9_0 (Signal.pure (121#32))
  let a_10_1 := peA a_10_0
  let p_10_1 := peP a_10_0 p_9_1 (Signal.pure (122#32))
  let a_10_2 := peA a_10_1
  let p_10_2 := peP a_10_1 p_9_2 (Signal.pure (123#32))
  let a_10_3 := peA a_10_2
  let p_10_3 := peP a_10_2 p_9_3 (Signal.pure (124#32))
  let a_10_4 := peA a_10_3
  let p_10_4 := peP a_10_3 p_9_4 (Signal.pure (125#32))
  let a_10_5 := peA a_10_4
  let p_10_5 := peP a_10_4 p_9_5 (Signal.pure (126#32))
  let a_10_6 := peA a_10_5
  let p_10_6 := peP a_10_5 p_9_6 (Signal.pure (127#32))
  let a_10_7 := peA a_10_6
  let p_10_7 := peP a_10_6 p_9_7 (Signal.pure (128#32))
  let a_10_8 := peA a_10_7
  let p_10_8 := peP a_10_7 p_9_8 (Signal.pure (129#32))
  let a_10_9 := peA a_10_8
  let p_10_9 := peP a_10_8 p_9_9 (Signal.pure (130#32))
  let a_10_10 := peA a_10_9
  let p_10_10 := peP a_10_9 p_9_10 (Signal.pure (131#32))
  let a_10_11 := peA a_10_10
  let p_10_11 := peP a_10_10 p_9_11 (Signal.pure (132#32))
  let a_11_0 := peA a11
  let p_11_0 := peP a11 p_10_0 (Signal.pure (133#32))
  let a_11_1 := peA a_11_0
  let p_11_1 := peP a_11_0 p_10_1 (Signal.pure (134#32))
  let a_11_2 := peA a_11_1
  let p_11_2 := peP a_11_1 p_10_2 (Signal.pure (135#32))
  let a_11_3 := peA a_11_2
  let p_11_3 := peP a_11_2 p_10_3 (Signal.pure (136#32))
  let a_11_4 := peA a_11_3
  let p_11_4 := peP a_11_3 p_10_4 (Signal.pure (137#32))
  let a_11_5 := peA a_11_4
  let p_11_5 := peP a_11_4 p_10_5 (Signal.pure (138#32))
  let a_11_6 := peA a_11_5
  let p_11_6 := peP a_11_5 p_10_6 (Signal.pure (139#32))
  let a_11_7 := peA a_11_6
  let p_11_7 := peP a_11_6 p_10_7 (Signal.pure (140#32))
  let a_11_8 := peA a_11_7
  let p_11_8 := peP a_11_7 p_10_8 (Signal.pure (141#32))
  let a_11_9 := peA a_11_8
  let p_11_9 := peP a_11_8 p_10_9 (Signal.pure (142#32))
  let a_11_10 := peA a_11_9
  let p_11_10 := peP a_11_9 p_10_10 (Signal.pure (143#32))
  let a_11_11 := peA a_11_10
  let p_11_11 := peP a_11_10 p_10_11 (Signal.pure (144#32))
  p_0_0 ++ p_0_1 ++ p_0_2 ++ p_0_3 ++ p_0_4 ++ p_0_5 ++ p_0_6 ++ p_0_7 ++ p_0_8 ++ p_0_9 ++ p_0_10 ++ p_0_11 ++ p_1_0 ++ p_1_1 ++ p_1_2 ++ p_1_3 ++ p_1_4 ++ p_1_5 ++ p_1_6 ++ p_1_7 ++ p_1_8 ++ p_1_9 ++ p_1_10 ++ p_1_11 ++ p_2_0 ++ p_2_1 ++ p_2_2 ++ p_2_3 ++ p_2_4 ++ p_2_5 ++ p_2_6 ++ p_2_7 ++ p_2_8 ++ p_2_9 ++ p_2_10 ++ p_2_11 ++ p_3_0 ++ p_3_1 ++ p_3_2 ++ p_3_3 ++ p_3_4 ++ p_3_5 ++ p_3_6 ++ p_3_7 ++ p_3_8 ++ p_3_9 ++ p_3_10 ++ p_3_11 ++ p_4_0 ++ p_4_1 ++ p_4_2 ++ p_4_3 ++ p_4_4 ++ p_4_5 ++ p_4_6 ++ p_4_7 ++ p_4_8 ++ p_4_9 ++ p_4_10 ++ p_4_11 ++ p_5_0 ++ p_5_1 ++ p_5_2 ++ p_5_3 ++ p_5_4 ++ p_5_5 ++ p_5_6 ++ p_5_7 ++ p_5_8 ++ p_5_9 ++ p_5_10 ++ p_5_11 ++ p_6_0 ++ p_6_1 ++ p_6_2 ++ p_6_3 ++ p_6_4 ++ p_6_5 ++ p_6_6 ++ p_6_7 ++ p_6_8 ++ p_6_9 ++ p_6_10 ++ p_6_11 ++ p_7_0 ++ p_7_1 ++ p_7_2 ++ p_7_3 ++ p_7_4 ++ p_7_5 ++ p_7_6 ++ p_7_7 ++ p_7_8 ++ p_7_9 ++ p_7_10 ++ p_7_11 ++ p_8_0 ++ p_8_1 ++ p_8_2 ++ p_8_3 ++ p_8_4 ++ p_8_5 ++ p_8_6 ++ p_8_7 ++ p_8_8 ++ p_8_9 ++ p_8_10 ++ p_8_11 ++ p_9_0 ++ p_9_1 ++ p_9_2 ++ p_9_3 ++ p_9_4 ++ p_9_5 ++ p_9_6 ++ p_9_7 ++ p_9_8 ++ p_9_9 ++ p_9_10 ++ p_9_11 ++ p_10_0 ++ p_10_1 ++ p_10_2 ++ p_10_3 ++ p_10_4 ++ p_10_5 ++ p_10_6 ++ p_10_7 ++ p_10_8 ++ p_10_9 ++ p_10_10 ++ p_10_11 ++ p_11_0 ++ p_11_1 ++ p_11_2 ++ p_11_3 ++ p_11_4 ++ p_11_5 ++ p_11_6 ++ p_11_7 ++ p_11_8 ++ p_11_9 ++ p_11_10 ++ p_11_11

open Lean Elab Command in
elab "#scale_probe" id:ident : command => do
  let declName ← liftCoreM (Lean.resolveGlobalConstNoOverload id)
  liftTermElabM do
    let t0 ← IO.monoMsNow
    let design ← Sparkle.Compiler.Elab.synthesizeHierarchical declName
    let stmts := design.modules.foldl (fun acc m => acc + m.body.length) 0
    IO.eprintln s!"stmts {stmts}"
    let t1 ← IO.monoMsNow
    let opt := design.modules.map Sparkle.IR.Optimize.optimizeModule
    let ostmts := opt.foldl (fun acc m => acc + m.body.length) 0
    IO.eprintln s!"opt_stmts {ostmts}"
    let t2 ← IO.monoMsNow
    let text := String.intercalate "\n" (opt.map Sparkle.Backend.Verilog.emitModule)
    let bytes := text.utf8ByteSize
    IO.eprintln s!"bytes {bytes}"
    let t3 ← IO.monoMsNow
    IO.println s!"SCALE variant=bus n=12 pes=144 elab_ms={t1 - t0} opt_ms={t2 - t1} emit_ms={t3 - t2} modules={design.modules.length} stmts={stmts} opt_stmts={ostmts} bytes={bytes}"

#scale_probe mesh

end GenScalingBus12
