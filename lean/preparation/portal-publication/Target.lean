import Mathlib

-- A square ring of radius r, measured from (r, 1-r).
def ZamanA395348.shellPoint (r d : ℤ) : ℤ × ℤ :=
  if d < 2*r then (r, d-r+1)
  else if d < 4*r then (3*r-1-d, r)
  else if d < 6*r then (-r, 5*r-1-d)
  else (d-7*r+1, -r)

-- The graph of the square spiral numbered from zero.
def ZamanA395348.IsCell (n : ℕ) (p : ℤ × ℤ) : Prop :=
  (n = 0 ∧ p = (0, 0)) ∨
    ∃ k d : ℕ, n = (2*k+1)*(2*k+1)+d ∧ d < 8*(k+1) ∧
      p = ZamanA395348.shellPoint ((k : ℤ)+1) (d : ℤ)

def ZamanA395348.Attacks (q p : ℤ × ℤ) : Prop :=
  q.1 = p.1 ∨ q.2 = p.2 ∨ q.1 + q.2 = p.1 + p.2 ∨ q.1 - q.2 = p.1 - p.2

def ZamanA395348.LabelAttacks (q p : ℕ) : Prop :=
  ∃ a b : ℤ × ℤ,
    ZamanA395348.IsCell q a ∧ ZamanA395348.IsCell p b ∧ ZamanA395348.Attacks a b

-- Even turns are Black and odd turns are Red.
def ZamanA395348.Legal (moves : ℕ → ℕ) (t n : ℕ) : Prop :=
  ∀ j : ℕ, j < t → moves j ≠ n ∧
    ((j : ℤ)%2 ≠ (t : ℤ)%2 → ¬ ZamanA395348.LabelAttacks (moves j) n)

def ZamanA395348.Greedy (moves : ℕ → ℕ) : Prop :=
  ∀ t : ℕ, ZamanA395348.Legal moves t (moves t) ∧
    ∀ n : ℕ, n < moves t → ¬ ZamanA395348.Legal moves t n

def wishpool_target_prop : Prop :=
  (∃! moves : ℕ → ℕ, ZamanA395348.Greedy moves) ∧
    ∀ moves : ℕ → ℕ, ZamanA395348.Greedy moves → ∀ n : ℕ, 2 ≤ n →
      moves (2*(n+4)) = moves (2*n) + 8*n + 34
