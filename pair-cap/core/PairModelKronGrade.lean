import PairModelKron

namespace Thomson.Radix.Kron

theorem twice (i : Nat) : i/25/25 = i/625 := by rw [Nat.div_div_eq_div_mul]

theorem budget_digits (i : Nat) : deg i + 24 * (i/25+i/625) = i := by
  suffices ∀ a b c d e n : Nat, a + 25*b=n → c + 25*d=b → e=d →
      a+c+e+24*(b+e)=n from
    this (i%25) (i/25) (i/25%25) (i/25/25) (i/625) i
      (Nat.mod_add_div _ _) (Nat.mod_add_div _ _) (twice i).symm
  intro a b c d e n h1 h2 h3
  omega

theorem div_add_le (i j n : Nat) (hn : 0 < n) : i/n+j/n ≤ (i+j)/n := by
  rw [Nat.le_div_iff_mul_le hn,Nat.add_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)

theorem degree_add (i j : Nat) : deg (i+j) ≤ deg i + deg j := by
  have h : i/25+j/25 + (i/625+j/625) ≤ (i+j)/25+(i+j)/625 :=
    Nat.add_le_add (div_add_le i j _ (by decide)) (div_add_le i j _ (by decide))
  have h1 := budget_digits i
  have h2 := budget_digits j
  have h3 := budget_digits (i+j)
  omega

theorem add_digit (i j : Nat) (h : i%25+j%25 < 25) :
    (i+j)%25=i%25+j%25 ∧ (i+j)/25=i/25+j/25 := by
  have he : i+j=i%25+j%25+25*(i/25+j/25) := by
    rw [Nat.mul_add,Nat.add_add_add_comm, Nat.mod_add_div, Nat.mod_add_div]
  rw [he,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide),
    Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h,Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem split_digits {i j : Nat} (h : deg i + deg j ≤ 24) :
    (i+j)%25=i%25+j%25 ∧ (i+j)/25%25=i/25%25+j/25%25 ∧ (i+j)/625=i/625+j/625 := by
  unfold deg at h
  have h1 := add_digit i j (by omega)
  have h2 := add_digit (i/25) (j/25) (by omega)
  rw [← twice,← twice i,← twice j,h1.2]
  exact ⟨h1.1,h2⟩

end Thomson.Radix.Kron
#print axioms Thomson.Radix.Kron.split_digits
