import CostLink
import Coeff

/- Type checks for Theorem 1 and the coefficient identities in Section 5. -/
open Finset Outer Q0011.CostLink
open scoped Classical

variable (n k : ℕ)

example : S n = number (fun F : Equiv.Perm (V n) =>
    ∀ i j : Fin n, ∃ x : V n, F x i ≠ F (flip j x) i) := rfl

#check @Q0011.CostLink.order_min

example (hn : 0 < n) :
    let N : ℕ := 2 ^ n
    let H : ℕ := (2 * N - 1) * 2 ^ (n ^ 2 + 2 * N - 1)
    S n = (∑ E : Finset (PairIndex n), ∑ B : Finset (V n),
      (-1 : ℤ) ^ (E.card + B.card) * ((run E B).value : ℤ)) ∧
    (∑ E : Finset (PairIndex n), ∑ B : Finset (V n), (run E B).calls) ≤ H ∧
    2 * (∑ E : Finset (PairIndex n), ∑ B : Finset (V n), (run E B).products) ≤ H :=
  count_and_work hn

example : Coeff.C n k = number (fun f : V n → V k =>
    (∀ i : Fin k, ∃ j : Fin n, ∀ x : V n, f x i = f (flip j x) i) ∧
    (∀ y : V k, Fintype.card {x // f x = y} = 2 ^ (n - k))) := rfl

example (E : Finset (PairIndex n)) :
    Coeff.nu E = ∑ B : Finset (V n), (-1 : ℤ) ^ B.card * ((run E B).value : ℤ) := by
  simp only [run_value, Coeff.nu]

example : Coeff.T n k = ∑ E : Finset (PairIndex n) with (E.image Prod.fst).card = k,
    (-1 : ℤ) ^ (E.card - k) * Coeff.nu E := rfl

local notation "den" => ((n.choose k : ℤ) * (Nat.factorial (2 ^ (n - k)) : ℤ) ^ (2 ^ k))
example : Coeff.T n k = Coeff.C n k * den := Coeff.coefficient n k
example (hk : k ≤ n) : den ≠ 0 := Coeff.denominator_ne_zero hk
example : den ∣ Coeff.T n k := Coeff.coefficient_dvd n k
example (hk : k ≤ n) : Coeff.C n k = Coeff.T n k / den := Coeff.coefficient_div hk
example : Coeff.C n 0 = 1 := Coeff.C_zero n
example : Coeff.T n n = Coeff.C n n := Coeff.T_all n
example : S n = ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * Coeff.T n k := Coeff.S_sum n

#print axioms Q0011.CostLink.count_and_work
#print axioms Q0011.CostLink.run_value
#print axioms Coeff.coefficient_div
#print axioms Coeff.S_sum
