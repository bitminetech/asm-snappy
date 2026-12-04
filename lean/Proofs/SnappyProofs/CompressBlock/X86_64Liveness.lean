import SnappyProofs.CompressBlock.X86_64ControlFlow

namespace Snappy.CompressBlock.X86_64

open X86

def eaRegs (address : Ea) : List GPR := address.base.toList ++ address.index.toList

def operandRegs : Operand → List GPR
  | .reg r _ => [r]
  | .mem a => eaRegs a
  | _ => []

def addedDestRegs (size : Size) (target : Operand) : List GPR :=
  match size, target with
  | .d, .reg _ | .q, .reg _ => []
  | _, op => operandRegs op

/-- The register inputs used by the observable scalar instruction. The
private save stores and their final reloads leave the listed ABI arguments
available without using the saved register values as public inputs. -/
def neededRegs : Op → List GPR
  | .mov size dst src => addedDestRegs size dst ++ operandRegs src
  | .movx _ size _ dst src => addedDestRegs size (.reg dst) ++ operandRegs src
  | .lea size dst ea => addedDestRegs size (.reg dst) ++ eaRegs ea
  | .imulr size dst src imm =>
    (if imm.isSome then addedDestRegs size (.reg dst) else [dst]) ++ operandRegs src
  | .bin .xor .d (.reg a) (.reg b) => if a == b then [] else [a, b]
  | .bin _ _ dst src => operandRegs dst ++ operandRegs src
  | .un _ _ dst => operandRegs dst
  | .shift _ _ dst amt => operandRegs dst ++ (if amt == .cl then [.rcx] else [])
  | .push _ _ | .pop _ _ => [.rsp]
  | .ret => [.rsp, .rax]
  | _ => []

def replacedReg : Op → List GPR
  | .mov _ (.reg dst) _ | .movx _ _ _ dst _ | .lea _ dst _ | .imulr _ dst _ _ => [dst]
  | .bin .cmp _ _ _ | .bin .test _ _ _ => []
  | .bin _ _ (.reg dst) _ | .un _ _ (.reg dst) | .shift _ _ (.reg dst) _ => [dst]
  | .push _ _ => [.rsp]
  | .pop _ (.reg dst) => [.rsp, dst]
  | _ => []

def requiredCondition : Op → Bool × Bool
  | .jcc .b _ | .jcc .ae _ => (true, false)
  | .jcc .e _ | .jcc .ne _ => (false, true)
  | .jcc .a _ | .jcc .be _ => (true, true)
  | _ => (false, false)

def definesCondition : Op → Bool
  | .bin .cmp _ _ _ | .bin .test _ _ _ => true
  | _ => false

def reflectedLiveness : List (Nat × Nat × Bool × Bool) := [
  (0, 0x00d4, false, false),
  (1, 0x00d4, false, false),
  (2, 0x00d4, false, false),
  (4, 0x00d4, false, false),
  (6, 0x00d4, false, false),
  (8, 0x00d4, false, false),
  (10, 0x00d4, false, false),
  (14, 0x00d4, false, false),
  (18, 0x00d4, false, false),
  (21, 0x01d4, false, false),
  (25, 0x0354, false, false),
  (28, 0x0750, false, false),
  (32, 0x0750, true, false),
  (38, 0x0750, false, false),
  (43, 0x0752, false, false),
  (49, 0x0f52, false, false),
  (56, 0x0f52, true, false),
  (58, 0x0f52, false, false),
  (61, 0x0f52, true, false),
  (63, 0x0f52, false, false),
  (66, 0x0f52, false, false),
  (68, 0x0f52, false, false),
  (70, 0x0f52, false, false),
  (74, 0x0756, false, false),
  (77, 0x0757, false, false),
  (84, 0x0757, false, false),
  (88, 0x0757, false, false),
  (91, 0x0757, true, false),
  (93, 0x0752, false, false),
  (97, 0x1752, false, false),
  (100, 0x3752, false, false),
  (106, 0x7752, false, false),
  (110, 0x7753, false, false),
  (116, 0x7753, false, false),
  (118, 0x7753, false, false),
  (121, 0xf752, false, false),
  (126, 0xf75a, false, false),
  (129, 0xb77a, false, false),
  (132, 0xf75a, false, false),
  (135, 0xf75b, false, false),
  (139, 0xf75b, false, false),
  (143, 0xf77b, false, false),
  (146, 0xf77a, false, false),
  (149, 0xf77a, true, true),
  (155, 0xf77a, false, false),
  (160, 0xf7fa, false, false),
  (165, 0x77fa, false, false),
  (169, 0x77fb, false, false),
  (175, 0x77fb, false, false),
  (177, 0x77fb, false, false),
  (180, 0xf7fa, false, false),
  (184, 0xf7fb, false, false),
  (188, 0xf7fa, false, true),
  (190, 0x77d2, false, false),
  (193, 0x77d3, false, false),
  (196, 0x77d3, false, false),
  (199, 0x77d3, false, false),
  (203, 0x77d3, true, false),
  (205, 0x77d3, false, false),
  (212, 0x77d7, false, false),
  (215, 0x77d3, false, false),
  (218, 0x77d3, false, false),
  (220, 0x77d3, false, false),
  (226, 0x77d3, true, false),
  (228, 0x77d3, false, false),
  (232, 0x77d3, false, false),
  (236, 0x77d3, false, false),
  (240, 0x77d3, false, false),
  (242, 0x77d3, false, false),
  (246, 0x77d3, false, false),
  (251, 0x77d3, false, false),
  (255, 0x77d3, false, false),
  (258, 0x77d3, false, false),
  (262, 0x57d7, false, false),
  (266, 0x57d7, true, false),
  (268, 0x57d7, false, false),
  (271, 0x5fd7, false, false),
  (274, 0x57d7, false, false),
  (278, 0x57d7, false, false),
  (282, 0x57d7, false, false),
  (286, 0x57d7, false, false),
  (288, 0x57d7, false, false),
  (291, 0x57d7, false, true),
  (293, 0x57d7, false, false),
  (297, 0x5fd7, false, false),
  (300, 0x57d7, false, false),
  (303, 0x57d7, false, false),
  (306, 0x57d7, false, false),
  (309, 0x57d7, false, false),
  (311, 0x57d2, false, false),
  (314, 0x5fd2, false, false),
  (318, 0x5fd2, false, false),
  (322, 0x5fd6, false, false),
  (325, 0x5fd6, true, false),
  (327, 0x5fd6, false, false),
  (332, 0x5fd7, false, false),
  (336, 0x5fd6, false, true),
  (338, 0x5fd6, false, false),
  (341, 0x5fd6, false, false),
  (344, 0x5fd6, false, false),
  (346, 0x5fd2, false, false),
  (349, 0x5fd3, false, false),
  (352, 0x5fd3, false, false),
  (355, 0x5f53, false, false),
  (359, 0x5f53, true, false),
  (361, 0x5f53, false, false),
  (365, 0x5f53, false, false),
  (370, 0x5f53, false, false),
  (374, 0x5f53, false, false),
  (378, 0x5f53, false, false),
  (380, 0x5f53, false, false),
  (384, 0x5f53, true, true),
  (386, 0x5f53, false, false),
  (390, 0x5f53, false, false),
  (395, 0x5f53, false, false),
  (399, 0x5f53, false, false),
  (403, 0x5f53, false, false),
  (407, 0x5f53, true, false),
  (409, 0x5f53, false, false),
  (416, 0x5f53, true, false),
  (418, 0x5f53, false, false),
  (421, 0x5f57, false, false),
  (425, 0x5f57, false, false),
  (429, 0x5f57, false, false),
  (433, 0x5f57, false, false),
  (437, 0x5f57, false, false),
  (440, 0x5f56, false, false),
  (444, 0x5f56, false, false),
  (447, 0x5f52, false, false),
  (451, 0x5752, false, false),
  (455, 0x5752, false, false),
  (457, 0x5f53, false, false),
  (460, 0x5f53, false, false),
  (464, 0x5f53, false, false),
  (468, 0x5f53, false, false),
  (471, 0x5f52, false, false),
  (476, 0x5752, false, false),
  (480, 0x5752, false, false),
  (483, 0x7752, false, false),
  (486, 0x7752, true, false),
  (488, 0x7752, false, false),
  (493, 0x7756, false, false),
  (495, 0x7757, false, false),
  (501, 0x7757, false, false),
  (503, 0x7757, false, false),
  (507, 0x7f57, false, false),
  (512, 0x7756, false, false),
  (516, 0x7756, false, false),
  (518, 0x7757, false, false),
  (524, 0x7757, false, false),
  (526, 0x7757, false, false),
  (530, 0x77d7, false, false),
  (535, 0x77d6, false, false),
  (539, 0x77d6, false, true),
  (545, 0x7756, false, false),
  (549, 0x7756, false, false),
  (551, 0x7753, false, false),
  (557, 0x7753, false, false),
  (559, 0x7753, false, false),
  (562, 0xf752, false, false),
  (565, 0xf752, false, false),
  (570, 0x2710, false, false),
  (573, 0x6710, false, false),
  (576, 0x6510, true, false),
  (582, 0x6510, false, false),
  (585, 0x2511, false, false),
  (588, 0x2511, false, false),
  (591, 0x2511, false, false),
  (595, 0x2511, true, false),
  (597, 0x2511, false, false),
  (604, 0x2515, false, false),
  (607, 0x2511, false, false),
  (610, 0x2511, false, false),
  (612, 0x2511, false, false),
  (618, 0x2511, true, false),
  (620, 0x2511, false, false),
  (624, 0x2511, false, false),
  (628, 0x2511, false, false),
  (632, 0x2511, false, false),
  (634, 0x2511, false, false),
  (638, 0x2511, false, false),
  (643, 0x2511, false, false),
  (647, 0x2511, false, false),
  (650, 0x2511, false, false),
  (654, 0x0415, false, false),
  (658, 0x0415, true, false),
  (660, 0x0415, false, false),
  (663, 0x0c15, false, false),
  (666, 0x0415, false, false),
  (670, 0x0415, false, false),
  (674, 0x0415, false, false),
  (678, 0x0415, false, false),
  (680, 0x0415, false, false),
  (683, 0x0415, false, true),
  (685, 0x0415, false, false),
  (689, 0x0c15, false, false),
  (692, 0x0415, false, false),
  (695, 0x0415, false, false),
  (698, 0x0415, false, false),
  (701, 0x0415, false, false),
  (703, 0x0410, false, false),
  (708, 0x0710, false, false),
  (711, 0x0710, false, true),
  (713, 0x0710, false, false),
  (716, 0x2710, false, false),
  (719, 0x6510, false, false),
  (722, 0x2511, false, false),
  (725, 0x2511, false, false),
  (728, 0x2511, false, false),
  (732, 0x2511, true, false),
  (734, 0x2511, false, false),
  (741, 0x2515, false, false),
  (744, 0x2511, false, false),
  (747, 0x2511, false, false),
  (749, 0x2511, false, false),
  (755, 0x2511, true, false),
  (757, 0x2511, false, false),
  (761, 0x2511, false, false),
  (765, 0x2511, false, false),
  (769, 0x2511, false, false),
  (771, 0x2511, false, false),
  (775, 0x2511, false, false),
  (780, 0x2511, false, false),
  (784, 0x2511, false, false),
  (787, 0x2511, false, false),
  (791, 0x0415, false, false),
  (795, 0x0415, true, false),
  (797, 0x0415, false, false),
  (800, 0x0c15, false, false),
  (803, 0x0415, false, false),
  (807, 0x0415, false, false),
  (811, 0x0415, false, false),
  (815, 0x0415, false, false),
  (817, 0x0415, false, false),
  (820, 0x0415, false, true),
  (822, 0x0415, false, false),
  (826, 0x0c15, false, false),
  (829, 0x0415, false, false),
  (832, 0x0415, false, false),
  (835, 0x0415, false, false),
  (838, 0x0415, false, false),
  (840, 0x0410, false, false),
  (844, 0x0414, false, false),
  (847, 0x0010, false, false),
  (849, 0x0011, false, false),
  (853, 0x0011, false, false),
  (855, 0x0011, false, false),
  (857, 0x0011, false, false),
  (859, 0x0011, false, false),
  (861, 0x0011, false, false),
  (862, 0x0011, false, false),
  (863, 0x0011, false, false)
]

def siteLive (offset : Nat) : Nat × Bool × Bool :=
  ((reflectedLiveness.find? fun row => row.1 == offset).map Prod.snd).getD (0, false, false)

def offsetUses (offset : Nat) (r : GPR) : Bool := (siteLive offset).1.testBit r.index.val

def localLivenessOK (site : Site) : Bool :=
  let op := site.instruction.op
  let atSite := siteLive site.offset
  let wanted := requiredCondition op
  (neededRegs op).all (offsetUses site.offset) &&
    (! wanted.1 || atSite.2.1) && (! wanted.2 || atSite.2.2) &&
    (successors site).all (fun next =>
      let nextLive := siteLive next
      let retained := GPR.all.all fun r =>
        !(offsetUses next r) || (replacedReg op).contains r || offsetUses site.offset r
      retained && (definesCondition op || (!nextLive.2.1 && !nextLive.2.2)) &&
        match op with
        | .pop _ (.reg r) => !offsetUses next r
        | _ => true)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
/-- All linked edges validate the reflected register dependency. Every
live condition has an immediately defining comparison or test on every
incoming edge, and each restored private register is dead at its successor. -/
theorem linked_live_dependencies : sites.all localLivenessOK = true := by
  decide +kernel

theorem entry_live_dependencies : siteLive 0 = (0xd4, false, false) := by
  decide +kernel

end Snappy.CompressBlock.X86_64
