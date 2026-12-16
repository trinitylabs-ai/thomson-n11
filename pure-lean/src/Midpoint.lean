import Domains
import GraphSeven
/- The exposure argument is generalized from the lab's Deg78/Core7.lean,
   StarBridge.nonneighbor_dot. We use a bound on the sum at a third
   site instead of requiring both endpoints to obey a common cap. -/
namespace Thomson.Price13.Mid
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable StarBridge
set_option maxHeartbeats 5400000
set_option maxRecDepth 7000

variable {p : Configuration 11} {fs : List Face}

theorem direct (hp : physical p fs) (i j : Fin 11) (hne : i ≠ j) :
    dot (p i) (p j) ≤ 5667263/10000000 := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact hp.2.2.2.2.2.1 i j h
  · rw [Thomson.dot_comm]; exact hp.2.2.2.2.2.1 j i h

theorem expose (hphys : physical p fs)
    (i j : Fin 11) (hij : i ≠ j) (hnb : j ∉ neighbors fs i)
    (A : ℝ) (hA : 0 ≤ A)
    (hsum3 : ∀ m, m ≠ i → m ≠ j → dot (p i) (p m) + dot (p j) (p m) ≤ A) :
    dot (p i) (p j) ≤ A - 1 := by
  have hdM := direct hphys i j hij
  obtain ⟨hs, _hnc, hsup, hcone, _hdisj, _hcap', _⟩ := hphys
  by_contra hcon
  push_neg at hcon
  have hu : ∀ k, dot (p k) (p k) = 1 := fun k => by simpa [dot, pow_two] using hs k
  have hji : dot (p j) (p i) = dot (p i) (p j) := by simp only [dot, Fin.sum_univ_three]; ring
  have hK : A < 1 + dot (p i) (p j) := by linarith
  have hd1 : -1 < dot (p i) (p j) := by linarith
  obtain ⟨L, hL, hL2⟩ : ∃ L : ℝ, 0 < L ∧ L ^ 2 = 2 + 2 * dot (p i) (p j) :=
    ⟨Real.sqrt (2 + 2 * dot (p i) (p j)), Real.sqrt_pos.mpr (by linarith), Real.sq_sqrt (by linarith)⟩
  let y : Fin 3 → ℝ := fun k => (p i k + p j k) / L
  have hdy : ∀ v, dot y v * L = dot (p i) v + dot (p j) v := by
    intro v; simp only [dot, Fin.sum_univ_three, y]; field_simp; ring
  have hdy' : ∀ v, dot v y * L = dot v (p i) + dot v (p j) := by
    intro v; simp only [dot, Fin.sum_univ_three, y]; field_simp; ring
  have hyy : dot y y = 1 := by
    have e := hdy y
    have e1 := hdy' (p i)
    have e2 := hdy' (p j)
    have c1 : dot (p i) y = dot y (p i) := by simp only [dot, Fin.sum_univ_three]; ring
    have c2 : dot (p j) y = dot y (p j) := by simp only [dot, Fin.sum_univ_three]; ring
    rw [c1, c2] at e
    rw [hu] at e1
    rw [hu, hji] at e2
    have hyL : (dot y y * L) * L = L ^ 2 := by
      rw [e]; nlinarith [e1, e2]
    have : dot y y * L ^ 2 = L ^ 2 := by nlinarith [hyL]
    have hL2' : 0 < L ^ 2 := by positivity
    field_simp at this ⊢
    nlinarith
  obtain ⟨f, hf, a, b, c, habc, hyf⟩ := hcone y hyy
  simp only [Bool.false_eq_true, if_false] at habc
  obtain ⟨ha, hb, hc⟩ := habc
  obtain ⟨n, hn, hpos, h2, h3, hup⟩ := hsup f hf
  have hcomb : ∀ v, dot y v = a * dot (p f.1) v + b * dot (p f.2.1) v + c * dot (p f.2.2) v := by
    intro v; simp only [dot, Fin.sum_univ_three, hyf]; ring
  have hcomb' : ∀ v, dot v y = a * dot v (p f.1) + b * dot v (p f.2.1) + c * dot v (p f.2.2) := by
    intro v; simp only [dot, Fin.sum_univ_three, hyf]; ring
  -- the support normal: (a+b+c) h L ≤ 2 h
  have hsum : (a + b + c) * L ≤ 2 := by
    have e1 := hcomb' n
    rw [h2, h3] at e1
    have e2 := hdy' n
    rw [e1] at e2
    have hi := hup i
    have hj := hup j
    have : (a + b + c) * L * dot n (p f.1) ≤ 2 * dot n (p f.1) := by nlinarith
    nlinarith
  -- the functional W(m) = (p i + p j)·p m
  have hWle : ∀ m, dot (p i) (p m) + dot (p j) (p m) ≤ 1 + dot (p i) (p j) := by
    intro m
    by_cases hmi : m = i
    · rw [hmi]; linarith [hu i, hji]
    · by_cases hmj : m = j
      · rw [hmj]; linarith [hu j]
      · exact (hsum3 m hmi hmj).trans hK.le
  have hWlt : ∀ m, m ≠ i → m ≠ j → dot (p i) (p m) + dot (p j) (p m) < 1 + dot (p i) (p j) := by
    intro m hmi hmj
    exact (hsum3 m hmi hmj).trans_lt hK
  have hyw : (a * (dot (p i) (p f.1) + dot (p j) (p f.1)) + b * (dot (p i) (p f.2.1) + dot (p j) (p f.2.1)) +
      c * (dot (p i) (p f.2.2) + dot (p j) (p f.2.2))) * L = 2 + 2 * dot (p i) (p j) := by
    have e1 := hdy (p i)
    have e2 := hdy (p j)
    rw [hcomb] at e1 e2
    rw [hu, hji] at e1
    rw [hu] at e2
    have c1 : ∀ m, dot (p m) (p i) = dot (p i) (p m) := fun m => by simp only [dot, Fin.sum_univ_three]; ring
    have c2 : ∀ m, dot (p m) (p j) = dot (p j) (p m) := fun m => by simp only [dot, Fin.sum_univ_three]; ring
    rw [c1, c1, c1] at e1
    rw [c2, c2, c2] at e2
    nlinarith [e1, e2]
  have hK2 : (a + b + c) * (1 + dot (p i) (p j)) * L ≤ 2 + 2 * dot (p i) (p j) := by
    nlinarith [hsum, hd1]
  have hgap : 0 ≤ a * (1 + dot (p i) (p j) - (dot (p i) (p f.1) + dot (p j) (p f.1))) ∧
      0 ≤ b * (1 + dot (p i) (p j) - (dot (p i) (p f.2.1) + dot (p j) (p f.2.1))) ∧
      0 ≤ c * (1 + dot (p i) (p j) - (dot (p i) (p f.2.2) + dot (p j) (p f.2.2))) :=
    ⟨mul_nonneg ha (sub_nonneg.mpr (hWle _)), mul_nonneg hb (sub_nonneg.mpr (hWle _)),
      mul_nonneg hc (sub_nonneg.mpr (hWle _))⟩
  have hzero : (a * (1 + dot (p i) (p j) - (dot (p i) (p f.1) + dot (p j) (p f.1))) +
      b * (1 + dot (p i) (p j) - (dot (p i) (p f.2.1) + dot (p j) (p f.2.1))) +
      c * (1 + dot (p i) (p j) - (dot (p i) (p f.2.2) + dot (p j) (p f.2.2)))) * L ≤ 0 := by
    nlinarith [hyw, hK2]
  have hz : ∀ (x : ℝ) (m : Fin 11), 0 ≤ x → x * (1 + dot (p i) (p j) - (dot (p i) (p m) + dot (p j) (p m))) = 0 →
      m ≠ i → m ≠ j → x = 0 := by
    intro x m hx0 hx hmi hmj
    have := hWlt m hmi hmj
    rcases mul_eq_zero.mp hx with h0 | h0
    · exact h0
    · linarith
  have hS : (a * (1 + dot (p i) (p j) - (dot (p i) (p f.1) + dot (p j) (p f.1))) +
      b * (1 + dot (p i) (p j) - (dot (p i) (p f.2.1) + dot (p j) (p f.2.1))) +
      c * (1 + dot (p i) (p j) - (dot (p i) (p f.2.2) + dot (p j) (p f.2.2)))) ≤ 0 := by
    by_contra hc'; push_neg at hc'; have := mul_pos hc' hL; linarith
  have z1 : a * (1 + dot (p i) (p j) - (dot (p i) (p f.1) + dot (p j) (p f.1))) = 0 := by
    linarith [hgap.1, hgap.2.1, hgap.2.2]
  have z2 : b * (1 + dot (p i) (p j) - (dot (p i) (p f.2.1) + dot (p j) (p f.2.1))) = 0 := by
    linarith [hgap.1, hgap.2.1, hgap.2.2]
  have z3 : c * (1 + dot (p i) (p j) - (dot (p i) (p f.2.2) + dot (p j) (p f.2.2))) = 0 := by
    linarith [hgap.1, hgap.2.1, hgap.2.2]
  -- if `v` is not a corner, every positive weight sits on `u`, and then `p i + p j ∥ p u`
  have key : ∀ (u v : Fin 11), (u = i ∧ v = j ∨ u = j ∧ v = i) → (f.1 = v ∨ f.2.1 = v ∨ f.2.2 = v) := by
    intro u v huv
    by_contra hnot
    push_neg at hnot
    obtain ⟨n1, n2, n3⟩ := hnot
    have hui : u = i ∨ u = j := by rcases huv with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
    have corner : ∀ (x : ℝ) (m : Fin 11), 0 ≤ x →
        x * (1 + dot (p i) (p j) - (dot (p i) (p m) + dot (p j) (p m))) = 0 → m ≠ v →
        ∀ v', x * dot (p m) v' = (if m = u then x else 0) * dot (p u) v' := by
      intro x m hx0 hx hmv v'
      by_cases hmu : m = u
      · subst hmu; simp
      · have hx00 : x = 0 := by
          rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hz x m hx0 hx (h1 ▸ hmu) (h2 ▸ hmv)
          · exact hz x m hx0 hx (h2 ▸ hmv) (h1 ▸ hmu)
        simp [hx00]
    obtain ⟨α, hα⟩ : ∃ α : ℝ, ∀ v', dot y v' = α * dot (p u) v' :=
      ⟨(if f.1 = u then a else 0) + (if f.2.1 = u then b else 0) + (if f.2.2 = u then c else 0), fun v' => by
        rw [hcomb v', corner a _ ha z1 n1 v', corner b _ hb z2 n2 v', corner c _ hc z3 n3 v']; ring⟩
    have g : ∀ v', α * dot (p u) v' * L = dot (p i) v' + dot (p j) v' := by
      intro v'; rw [← hα v']; exact hdy v'
    have g1 := g (p i)
    have g2 := g (p j)
    have hdi : dot (p i) (p i) = 1 := hu i
    have hdj : dot (p j) (p j) = 1 := hu j
    have hpos1 : 0 < (1 + dot (p i) (p j)) * (1 - dot (p i) (p j)) := mul_pos (by linarith) (by linarith)
    rcases hui with hui | hui
    · rw [hui] at g1 g2
      rw [hdi, hji] at g1
      rw [hdj] at g2
      have e : (1 + dot (p i) (p j)) * (dot (p i) (p j) - 1) = 0 := by
        linear_combination (-dot (p i) (p j)) * g1 + g2
      nlinarith [e, hpos1]
    · rw [hui] at g1 g2
      rw [hdi, hji] at g1
      rw [hdj] at g2
      have e : (1 + dot (p i) (p j)) * (dot (p i) (p j) - 1) = 0 := by
        linear_combination g1 + (-dot (p i) (p j)) * g2
      nlinarith [e, hpos1]
  have hfi := key j i (Or.inr ⟨rfl, rfl⟩)
  have hfj := key i j (Or.inl ⟨rfl, rfl⟩)
  apply hnb
  simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, bne_iff_ne, ne_eq,
    List.any_eq_true]
  refine ⟨hij, f, hf, ?_⟩
  simp only [hasVertex, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  exact ⟨by rcases hfi with h | h | h <;> simp [h], by rcases hfj with h | h | h <;> simp [h]⟩


theorem apart (hp : physical p fs) (i j : Fin 11) (hij : i ≠ j)
    (hn : j ∉ neighbors fs i)
    (h0 : ∀ m, m ∈ neighbors fs i → m ∉ neighbors fs j) :
    dot (p i) (p j) ≤ -3668187/10000000 := by
  have hc (u v : Fin 11) (hne : u ≠ v) (h : v ∉ neighbors fs u) :
      dot (p u) (p v) ≤ 1334526/10000000 := by
    have hl := nonneighbor_dot hp (5667263/10000000) (by norm_num) (by norm_num)
      (direct hp) u v hne h
    linarith only [hl]
  have hm : ∀ m, m ≠ i → m ≠ j →
      dot (p i) (p m) + dot (p j) (p m) ≤ 7001789/10000000 := by
    intro m hi hj
    by_cases h : m ∈ neighbors fs i
    · linarith only [direct hp i m hi.symm, hc j m hj.symm (h0 m h)]
    · linarith only [direct hp j m hj.symm, hc i m hi.symm h]
  have he := expose hp i j hij hn (7001789/10000000) (by norm_num) hm
  have hu : ∀ k, dot (p k) (p k) = 1 := fun k => by simpa [dot,pow_two] using hp.1 k
  have hji : dot (p j) (p i) = dot (p i) (p j) := Thomson.dot_comm _ _
  have hmax (m : Fin 11) : dot (p i) (p m) + dot (p j) (p m) ≤ 7001789/10000000 := by
    by_cases hi : m = i
    · rw [hi, hu, hji]; linarith only [he]
    by_cases hj : m = j
    · rw [hj,hu];linarith only [he]
    exact hm m hi hj
  by_contra! H
  have hd1 : -1 < dot (p i) (p j) := by linarith only [H]
  obtain ⟨L, hL, hL2⟩ : ∃ L : ℝ, 0 < L ∧ L ^ 2 = 2 + 2 * dot (p i) (p j) :=
    ⟨Real.sqrt (2 + 2 * dot (p i) (p j)), Real.sqrt_pos.mpr (by linarith), Real.sq_sqrt (by linarith)⟩
  let y : Fin 3 → ℝ := fun k => (p i k + p j k) / L
  have hdy : ∀ v, dot y v * L = dot (p i) v + dot (p j) v := by
    intro v; simp only [dot, Fin.sum_univ_three, y]; field_simp; ring
  have hdy' : ∀ v, dot v y * L = dot v (p i) + dot v (p j) := by
    intro v; simp only [dot, Fin.sum_univ_three, y]; field_simp; ring
  have hyy : dot y y = 1 := by
    have e := hdy y
    have e1 := hdy' (p i)
    have e2 := hdy' (p j)
    have c1 : dot (p i) y = dot y (p i) := by simp only [dot, Fin.sum_univ_three]; ring
    have c2 : dot (p j) y = dot y (p j) := by simp only [dot, Fin.sum_univ_three]; ring
    rw [c1, c2] at e
    rw [hu] at e1
    rw [hu, hji] at e2
    have hyL : (dot y y * L) * L = L ^ 2 := by
      rw [e]; nlinarith [e1, e2]
    have : dot y y * L ^ 2 = L ^ 2 := by nlinarith [hyL]
    have hL2' : 0 < L ^ 2 := by positivity
    field_simp at this ⊢
    nlinarith

  obtain ⟨r,hr,hR⟩ := hp.2.2.2.2.2.2
  have hcos : (6222/10000 : ℝ) ≤ Real.cos (r * Real.pi / 180) := by
    rcases hR.eq_or_lt with rfl | h
    · exact Degree9Const.cos_lb_radius
    · exact Degree9Const.cos_radius_ge hr.1 h
  obtain ⟨m,hmy⟩ := hr.2.2.1 y hyy
  have hupper : (6222/10000:ℝ)*L ≤ 7001789/10000000 :=
    (mul_le_mul_of_nonneg_right (hcos.trans hmy) hL.le).trans ((hdy (p m)).trans_le (hmax m))
  have hsq := pow_le_pow_left₀ (by positivity) hupper 2
  rw [mul_pow,hL2] at hsq
  linarith only [hsq,H]
end Thomson.Price13.Mid
#print axioms Thomson.Price13.Mid.apart
