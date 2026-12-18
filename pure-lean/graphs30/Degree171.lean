import DegreeLedger
namespace Thomson.Graph18.Joined.Deg.G171
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Frame3D Thomson.Sectors Thomson.G260 Thomson.Price13 Real
open Thomson.Price13.Poly Thomson.Graph18.Fixed Thomson.Price13.Block
set_option maxHeartbeats 0
set_option maxRecDepth 28000
def mesh : List Face := [(0,1,2), (0,1,3), (0,2,4), (0,3,4), (1,2,5), (1,3,5), (2,4,6), (2,5,6), (3,4,7), (3,5,7), (4,6,8), (4,7,8), (5,6,9), (5,7,9), (6,8,10), (6,9,10), (7,8,10), (7,9,10)]
def pkg : Data := ⟨[0, 0, 1, 1, 2, 2, 2, 2, 0, 0, 0], [
  [⟨1,[-2138, -9683838, 9547613]⟩, ⟨1,[22675654736, -11028501285, -11180777709]⟩, ⟨1,[716958815379850, 726713575306769, 737242897783923]⟩],
  [⟨1,[28622694437, 7536874629, -34056740079]⟩, ⟨1,[440160986463804, 454417826539599, 470493757451466]⟩],
  [⟨1,[-2633421, -365367, 2770466]⟩, ⟨1,[10007070810, -17016345115, 7267953999]⟩, ⟨1,[209371879437224, 220554506846530, 228101661389863]⟩],
  [],
  [],
  [],
  [],
  []]⟩
def p0 : P := [-12399468468739051836830265432640, 57379208635678432236895264635456, 37198405406217155510490796297920, 14027706879749419254469454565440, 0, 0, 0, 0, 0]
def p1 : P := [-12801087936776533057333178462016, 57824875091524041033609377205568, 38403263810329599171999535386048, 14776931662887777568095926424640, 0, 0, 0, 0, 0]
def p2 : P := [-13253951707526613989436639753024, 58487767546600717095377932436224, 39761855122579841968309919259072, 15282583558617539736995451301120, 0, 0, 0, 0, 0]
def p3 : P := [-13215715912561764124670653980288, 58258711614331760392389965773952, 39647147737685292374011961940864, 15566173049559055952400143620480, 0, 0, 0, 0, 0]
def p4 : P := [-13683248025911235904774850972352, 58918546978409288686548388855488, 41049744077733707714324552917056, 16098831780813245519959523034560, 0, 0, 0, 0, 0]
def p5 : P := [-14167320125482269632506270425408, 59581636926129599771324274494720, 42501960376446808897518811276224, 16649717754124441562861154536320, 0, 0, 0, 0, 0]
theorem credited : win pkg 43987963 = true := by decide +kernel
theorem link (t : Fin 1249) (ht : t.val = 171) : mesh = faces t := by
  have h : t = 171 := Fin.ext ht
  subst t
  decide +kernel
theorem code0_0 : quotePair pkg 0 0 = p0 := by decide +kernel
theorem code0_1 : quotePair pkg 0 1 = p1 := by decide +kernel
theorem code0_2 : quotePair pkg 0 2 = p2 := by decide +kernel
theorem code1_0 : quotePair pkg 1 0 = p1 := by decide +kernel
theorem code1_1 : quotePair pkg 1 1 = p3 := by decide +kernel
theorem code1_2 : quotePair pkg 1 2 = p4 := by decide +kernel
theorem code2_0 : quotePair pkg 2 0 = p2 := by decide +kernel
theorem code2_2 : quotePair pkg 2 2 = p5 := by decide +kernel
theorem u0_0 : checkLine p0 (hiI false) (lineN false (391757) (.split (.split (.split (.split .leaf .leaf) (.split .leaf (.split .leaf .leaf))) (.split (.split .leaf .leaf) .leaf)) (.split .leaf (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) .leaf) .leaf))))) = true := by decide +kernel
#print axioms u0_0
theorem u0_1 : checkLine p0 (hiI true) (lineN true (391795) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf)))) .leaf)) = true := by decide +kernel
#print axioms u0_1
theorem u1_0 : checkLine p1 (hiI false) (lineN false (392965) (.split (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf (.split .leaf .leaf)))) (.split (.split (.split .leaf .leaf) .leaf) .leaf)) (.split .leaf (.split (.split .leaf .leaf) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) .leaf)) .leaf))))) = true := by decide +kernel
#print axioms u1_0
theorem u2_0 : checkLine p2 (hiI false) (lineN false (394213) (.split (.split (.split (.split .leaf .leaf) (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf))) .leaf) (.split .leaf (.split .leaf (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) .leaf)))))) = true := by decide +kernel
#print axioms u2_0
theorem u3_0 : checkLine p3 (hiI false) (lineN false (394126) (.split (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf)))) .leaf) (.split .leaf (.split .leaf (.split (.split .leaf .leaf) (.split .leaf .leaf)))))) = true := by decide +kernel
#print axioms u3_0
theorem u4_0 : checkLine p4 (hiI false) (lineN false (395354) (.split (.split (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) .leaf))) .leaf) (.split .leaf (.split .leaf (.split .leaf (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) .leaf))))))) = true := by decide +kernel
#print axioms u4_0
theorem u5_0 : checkLine p5 (hiI false) (lineN false (396498) (.split (.split (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf)) .leaf)) .leaf) (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))))))) = true := by decide +kernel
#print axioms u5_0
noncomputable def net (p : Configuration 11) : ℝ :=
  (cutPay p1 (dot (p 1) (p 2)) + cutPay p1 (dot (p 0) (p 2)) + cutPay p0 (dot (p 0) (p 1))) +
  (cutPay p1 (dot (p 1) (p 3)) + cutPay p1 (dot (p 0) (p 3)) + cutPay p0 (dot (p 0) (p 1))) +
  (cutPay p4 (dot (p 2) (p 4)) + cutPay p2 (dot (p 0) (p 4)) + cutPay p1 (dot (p 0) (p 2))) +
  (cutPay p4 (dot (p 3) (p 4)) + cutPay p2 (dot (p 0) (p 4)) + cutPay p1 (dot (p 0) (p 3))) +
  (cutPay p4 (dot (p 2) (p 5)) + cutPay p2 (dot (p 1) (p 5)) + cutPay p1 (dot (p 1) (p 2))) +
  (cutPay p4 (dot (p 3) (p 5)) + cutPay p2 (dot (p 1) (p 5)) + cutPay p1 (dot (p 1) (p 3))) +
  (cutPay p5 (dot (p 4) (p 6)) + cutPay p4 (dot (p 2) (p 6)) + cutPay p4 (dot (p 2) (p 4))) +
  (cutPay p5 (dot (p 5) (p 6)) + cutPay p4 (dot (p 2) (p 6)) + cutPay p4 (dot (p 2) (p 5))) +
  (cutPay p5 (dot (p 4) (p 7)) + cutPay p4 (dot (p 3) (p 7)) + cutPay p4 (dot (p 3) (p 4))) +
  (cutPay p5 (dot (p 5) (p 7)) + cutPay p4 (dot (p 3) (p 7)) + cutPay p4 (dot (p 3) (p 5))) +
  (cutPay p2 (dot (p 6) (p 8)) + cutPay p2 (dot (p 4) (p 8)) + cutPay p5 (dot (p 4) (p 6))) +
  (cutPay p2 (dot (p 7) (p 8)) + cutPay p2 (dot (p 4) (p 8)) + cutPay p5 (dot (p 4) (p 7))) +
  (cutPay p2 (dot (p 6) (p 9)) + cutPay p2 (dot (p 5) (p 9)) + cutPay p5 (dot (p 5) (p 6))) +
  (cutPay p2 (dot (p 7) (p 9)) + cutPay p2 (dot (p 5) (p 9)) + cutPay p5 (dot (p 5) (p 7))) +
  (cutPay p0 (dot (p 8) (p 10)) + cutPay p2 (dot (p 6) (p 10)) + cutPay p2 (dot (p 6) (p 8))) +
  (cutPay p0 (dot (p 9) (p 10)) + cutPay p2 (dot (p 6) (p 10)) + cutPay p2 (dot (p 6) (p 9))) +
  (cutPay p0 (dot (p 8) (p 10)) + cutPay p2 (dot (p 7) (p 10)) + cutPay p2 (dot (p 7) (p 8))) +
  (cutPay p0 (dot (p 9) (p 10)) + cutPay p2 (dot (p 7) (p 10)) + cutPay p2 (dot (p 7) (p 9)))
noncomputable def outs (p : Configuration 11) : ℝ :=
  cutPay p2 (dot (p 0) (p 5)) +
  cutPay p2 (dot (p 0) (p 6)) +
  cutPay p2 (dot (p 0) (p 7)) +
  cutPay p0 (dot (p 0) (p 8)) +
  cutPay p0 (dot (p 0) (p 9)) +
  cutPay p0 (dot (p 0) (p 10)) +
  cutPay p2 (dot (p 1) (p 4)) +
  cutPay p2 (dot (p 1) (p 6)) +
  cutPay p2 (dot (p 1) (p 7)) +
  cutPay p0 (dot (p 1) (p 8)) +
  cutPay p0 (dot (p 1) (p 9)) +
  cutPay p0 (dot (p 1) (p 10)) +
  cutPay p3 (dot (p 2) (p 3)) +
  cutPay p4 (dot (p 2) (p 7)) +
  cutPay p1 (dot (p 2) (p 8)) +
  cutPay p1 (dot (p 2) (p 9)) +
  cutPay p1 (dot (p 2) (p 10)) +
  cutPay p4 (dot (p 3) (p 6)) +
  cutPay p1 (dot (p 3) (p 8)) +
  cutPay p1 (dot (p 3) (p 9)) +
  cutPay p1 (dot (p 3) (p 10)) +
  cutPay p5 (dot (p 4) (p 5)) +
  cutPay p2 (dot (p 4) (p 9)) +
  cutPay p2 (dot (p 4) (p 10)) +
  cutPay p2 (dot (p 5) (p 8)) +
  cutPay p2 (dot (p 5) (p 10)) +
  cutPay p5 (dot (p 6) (p 7)) +
  cutPay p0 (dot (p 8) (p 9))
theorem balance (p : Configuration 11) : 2 * strict (pair p pkg) = net p + 2 * outs p := by
  have enum : off = [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (6, 7), (6, 8), (6, 9), (6, 10), (7, 8), (7, 9), (7, 10), (8, 9), (8, 10), (9, 10)] := by decide +kernel
  rw [strict_off,enum]
  simp only [weigh,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,add_zero]
  change 2 * (cutPay (quotePair pkg 0 0) (dot (p 0) (p 1)) + (
      cutPay (quotePair pkg 0 1) (dot (p 0) (p 2)) + (
      cutPay (quotePair pkg 0 1) (dot (p 0) (p 3)) + (
      cutPay (quotePair pkg 0 2) (dot (p 0) (p 4)) + (
      cutPay (quotePair pkg 0 2) (dot (p 0) (p 5)) + (
      cutPay (quotePair pkg 0 2) (dot (p 0) (p 6)) + (
      cutPay (quotePair pkg 0 2) (dot (p 0) (p 7)) + (
      cutPay (quotePair pkg 0 0) (dot (p 0) (p 8)) + (
      cutPay (quotePair pkg 0 0) (dot (p 0) (p 9)) + (
      cutPay (quotePair pkg 0 0) (dot (p 0) (p 10)) + (
      cutPay (quotePair pkg 0 1) (dot (p 1) (p 2)) + (
      cutPay (quotePair pkg 0 1) (dot (p 1) (p 3)) + (
      cutPay (quotePair pkg 0 2) (dot (p 1) (p 4)) + (
      cutPay (quotePair pkg 0 2) (dot (p 1) (p 5)) + (
      cutPay (quotePair pkg 0 2) (dot (p 1) (p 6)) + (
      cutPay (quotePair pkg 0 2) (dot (p 1) (p 7)) + (
      cutPay (quotePair pkg 0 0) (dot (p 1) (p 8)) + (
      cutPay (quotePair pkg 0 0) (dot (p 1) (p 9)) + (
      cutPay (quotePair pkg 0 0) (dot (p 1) (p 10)) + (
      cutPay (quotePair pkg 1 1) (dot (p 2) (p 3)) + (
      cutPay (quotePair pkg 1 2) (dot (p 2) (p 4)) + (
      cutPay (quotePair pkg 1 2) (dot (p 2) (p 5)) + (
      cutPay (quotePair pkg 1 2) (dot (p 2) (p 6)) + (
      cutPay (quotePair pkg 1 2) (dot (p 2) (p 7)) + (
      cutPay (quotePair pkg 1 0) (dot (p 2) (p 8)) + (
      cutPay (quotePair pkg 1 0) (dot (p 2) (p 9)) + (
      cutPay (quotePair pkg 1 0) (dot (p 2) (p 10)) + (
      cutPay (quotePair pkg 1 2) (dot (p 3) (p 4)) + (
      cutPay (quotePair pkg 1 2) (dot (p 3) (p 5)) + (
      cutPay (quotePair pkg 1 2) (dot (p 3) (p 6)) + (
      cutPay (quotePair pkg 1 2) (dot (p 3) (p 7)) + (
      cutPay (quotePair pkg 1 0) (dot (p 3) (p 8)) + (
      cutPay (quotePair pkg 1 0) (dot (p 3) (p 9)) + (
      cutPay (quotePair pkg 1 0) (dot (p 3) (p 10)) + (
      cutPay (quotePair pkg 2 2) (dot (p 4) (p 5)) + (
      cutPay (quotePair pkg 2 2) (dot (p 4) (p 6)) + (
      cutPay (quotePair pkg 2 2) (dot (p 4) (p 7)) + (
      cutPay (quotePair pkg 2 0) (dot (p 4) (p 8)) + (
      cutPay (quotePair pkg 2 0) (dot (p 4) (p 9)) + (
      cutPay (quotePair pkg 2 0) (dot (p 4) (p 10)) + (
      cutPay (quotePair pkg 2 2) (dot (p 5) (p 6)) + (
      cutPay (quotePair pkg 2 2) (dot (p 5) (p 7)) + (
      cutPay (quotePair pkg 2 0) (dot (p 5) (p 8)) + (
      cutPay (quotePair pkg 2 0) (dot (p 5) (p 9)) + (
      cutPay (quotePair pkg 2 0) (dot (p 5) (p 10)) + (
      cutPay (quotePair pkg 2 2) (dot (p 6) (p 7)) + (
      cutPay (quotePair pkg 2 0) (dot (p 6) (p 8)) + (
      cutPay (quotePair pkg 2 0) (dot (p 6) (p 9)) + (
      cutPay (quotePair pkg 2 0) (dot (p 6) (p 10)) + (
      cutPay (quotePair pkg 2 0) (dot (p 7) (p 8)) + (
      cutPay (quotePair pkg 2 0) (dot (p 7) (p 9)) + (
      cutPay (quotePair pkg 2 0) (dot (p 7) (p 10)) + (
      cutPay (quotePair pkg 0 0) (dot (p 8) (p 9)) + (
      cutPay (quotePair pkg 0 0) (dot (p 8) (p 10)) + (
      cutPay (quotePair pkg 0 0) (dot (p 9) (p 10))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = net p + 2 * outs p
  simp only [net,outs,code0_0,code0_1,code0_2,code1_0,code1_1,code1_2,code2_0,code2_2]
  ring
theorem total_out (p : Configuration 11) (hp : physical p mesh) : (11020201:ℝ) ≤ outs p := by
  have n0_5 := Deg.out hp (i:=0) (j:=5) u2_0 (by decide +kernel)
  have n0_6 := Deg.out hp (i:=0) (j:=6) u2_0 (by decide +kernel)
  have n0_7 := Deg.out hp (i:=0) (j:=7) u2_0 (by decide +kernel)
  have n0_8 := Deg.out hp (i:=0) (j:=8) u0_0 (by decide +kernel)
  have n0_9 := Deg.out hp (i:=0) (j:=9) u0_1 (by decide +kernel)
  have n0_10 := Deg.out hp (i:=0) (j:=10) u0_1 (by decide +kernel)
  have n1_4 := Deg.out hp (i:=1) (j:=4) u2_0 (by decide +kernel)
  have n1_6 := Deg.out hp (i:=1) (j:=6) u2_0 (by decide +kernel)
  have n1_7 := Deg.out hp (i:=1) (j:=7) u2_0 (by decide +kernel)
  have n1_8 := Deg.out hp (i:=1) (j:=8) u0_1 (by decide +kernel)
  have n1_9 := Deg.out hp (i:=1) (j:=9) u0_0 (by decide +kernel)
  have n1_10 := Deg.out hp (i:=1) (j:=10) u0_1 (by decide +kernel)
  have n2_3 := Deg.out hp (i:=2) (j:=3) u3_0 (by decide +kernel)
  have n2_7 := Deg.out hp (i:=2) (j:=7) u4_0 (by decide +kernel)
  have n2_8 := Deg.out hp (i:=2) (j:=8) u1_0 (by decide +kernel)
  have n2_9 := Deg.out hp (i:=2) (j:=9) u1_0 (by decide +kernel)
  have n2_10 := Deg.out hp (i:=2) (j:=10) u1_0 (by decide +kernel)
  have n3_6 := Deg.out hp (i:=3) (j:=6) u4_0 (by decide +kernel)
  have n3_8 := Deg.out hp (i:=3) (j:=8) u1_0 (by decide +kernel)
  have n3_9 := Deg.out hp (i:=3) (j:=9) u1_0 (by decide +kernel)
  have n3_10 := Deg.out hp (i:=3) (j:=10) u1_0 (by decide +kernel)
  have n4_5 := Deg.out hp (i:=4) (j:=5) u5_0 (by decide +kernel)
  have n4_9 := Deg.out hp (i:=4) (j:=9) u2_0 (by decide +kernel)
  have n4_10 := Deg.out hp (i:=4) (j:=10) u2_0 (by decide +kernel)
  have n5_8 := Deg.out hp (i:=5) (j:=8) u2_0 (by decide +kernel)
  have n5_10 := Deg.out hp (i:=5) (j:=10) u2_0 (by decide +kernel)
  have n6_7 := Deg.out hp (i:=6) (j:=7) u5_0 (by decide +kernel)
  have n8_9 := Deg.out hp (i:=8) (j:=9) u0_0 (by decide +kernel)
  unfold outs
  linear_combination n0_5 + n0_6 + n0_7 + n0_8 + n0_9 + n0_10 + n1_4 + n1_6 + n1_7 + n1_8 + n1_9 + n1_10 + n2_3 + n2_7 + n2_8 + n2_9 + n2_10 + n3_6 + n3_8 + n3_9 + n3_10 + n4_5 + n4_9 + n4_10 + n5_8 + n5_10 + n6_7 + n8_9
#print axioms total_out
#print axioms balance
#print axioms credited
end Thomson.Graph18.Joined.Deg.G171
