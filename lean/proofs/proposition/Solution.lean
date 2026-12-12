-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Combinatorics.Polyomino.OeisA395348FourLag

open SpiralQueens

private theorem a395348_shellPoint_eq (r d : ℤ)
    (hr : 0 < r) (hd : 0 ≤ d) (hu : d < 8*r) :
    ZamanA395348.shellPoint r d = shellPoint r d := by
  unfold ZamanA395348.shellPoint shellPoint
  split_ifs <;> apply Prod.ext <;> dsimp <;> omega

private theorem a395348_shell_gap (a b : ℕ) (hab : a < b) :
    (2*a+1)*(2*a+1)+8*(a+1) ≤ (2*b+1)*(2*b+1) := by
  have h : 2*(a+1)+1 ≤ 2*b+1 := by omega
  calc
    (2*a+1)*(2*a+1)+8*(a+1) = (2*(a+1)+1)*(2*(a+1)+1) := by ring
    _ ≤ (2*b+1)*(2*b+1) := Nat.mul_le_mul h h

private theorem a395348_shell_unique {n k d l e : ℕ}
    (hk : n = (2*k+1)*(2*k+1)+d) (hd : d < 8*(k+1))
    (hl : n = (2*l+1)*(2*l+1)+e) (he : e < 8*(l+1)) :
    k = l ∧ d = e := by
  have hkl : k = l := by
    rcases lt_trichotomy k l with h | h | h
    · have hgap := a395348_shell_gap k l h
      omega
    · exact h
    · have hgap := a395348_shell_gap l k h
      omega
  subst l
  exact ⟨rfl, by omega⟩

private theorem a395348_spiral_cell (n : ℕ) :
    ZamanA395348.IsCell n (spiral n) := by
  unfold ZamanA395348.IsCell
  by_cases hz : n = 0
  · subst n
    exact Or.inl ⟨rfl, rfl⟩
  obtain ⟨k, d, h, hd, hs⟩ := spiral_shells (by omega : 0 < n)
  refine Or.inr ⟨k, d, ?_, ?_, ?_⟩
  · omega
  · omega
  · exact hs.trans (a395348_shellPoint_eq ((k : ℤ)+1) (d : ℤ)
      (by omega) (by omega) (by omega)).symm

private theorem a395348_cell_unique {n : ℕ} {p q : ℤ × ℤ}
    (hp : ZamanA395348.IsCell n p) (hq : ZamanA395348.IsCell n q) : p = q := by
  unfold ZamanA395348.IsCell at hp hq
  rcases hp with ⟨h0, rfl⟩ | ⟨k, d, hk, hd, rfl⟩
  · rcases hq with ⟨_, rfl⟩ | ⟨l, e, hl, he, rfl⟩
    · rfl
    · have hpos : 0 < (2*l+1)*(2*l+1) := Nat.mul_pos (by omega) (by omega)
      omega
  · rcases hq with ⟨h0, rfl⟩ | ⟨l, e, hl, he, rfl⟩
    · have hpos : 0 < (2*k+1)*(2*k+1) := Nat.mul_pos (by omega) (by omega)
      omega
    · obtain ⟨rfl, rfl⟩ := a395348_shell_unique hk hd hl he
      rfl

private theorem a395348_labelAttacks_iff (q p : ℕ) :
    ZamanA395348.LabelAttacks q p ↔ SpiralQueens.Attacks (spiral q) (spiral p) := by
  unfold ZamanA395348.LabelAttacks
  constructor
  · rintro ⟨a, b, ha, hb, hab⟩
    rw [a395348_cell_unique ha (a395348_spiral_cell q),
      a395348_cell_unique hb (a395348_spiral_cell p)] at hab
    exact hab
  · intro h
    exact ⟨spiral q, spiral p, a395348_spiral_cell q, a395348_spiral_cell p, h⟩

private theorem a395348_legal_iff (moves : ℕ → ℕ) (t n : ℕ) :
    ZamanA395348.Legal moves t n ↔ SpiralQueens.SpiralLegal moves t n := by
  unfold ZamanA395348.Legal SpiralQueens.SpiralLegal
  simp only [a395348_labelAttacks_iff]

private theorem a395348_greedy_iff (moves : ℕ → ℕ) :
    ZamanA395348.Greedy moves ↔ SpiralQueens.SpiralGreedy moves := by
  unfold ZamanA395348.Greedy SpiralQueens.SpiralGreedy
  simp only [a395348_legal_iff]

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop, a395348_greedy_iff] using SpiralQueens.a395348_four_lag
