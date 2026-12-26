import Outer
import InnerCore
import Mathlib.Data.List.FinRange

/-! Relating the two verified finite sums. -/

namespace Q0011.Connect

open Outer
open scoped Classical
noncomputable section

variable {n : ℕ}

theorem key_eq_cell (E : Finset (PairIndex n)) : key E = Inner.cell E := rfl

theorem key_injective (E : Finset (PairIndex n)) (x : V n) :
    Function.Injective (fun i => key E i x) := by
  intro i j h
  exact congrArg Prod.fst h

/-- The two descriptions can select different Fintype instances on the same subtype. -/
private theorem agree_card {Y : Type} (f g : Fintype Y) :
    @Fintype.card Y f = @Fintype.card Y g := by
  rw [Subsingleton.elim f g]

/-- The inner tree uses the same free bits as the table. Distinct output
rows retain distinct keys even at a single input. -/
theorem Z_eq_evaluate (E : Finset (PairIndex n)) (B : Finset (V n)) (tree : Inner.Tree (V n))
    (hall : tree.region = Set.univ) :
    Z E B = (Inner.evaluate (key E) (fun _ y => y ∉ B) tree ∅ (fun _ => false) : ℤ) := by
  rw [Z_eq_tables, Inner.evaluate_all (key E) (fun _ y => y ∉ B) (key_injective E) tree hall]
  unfold number
  apply congrArg (fun m : ℕ => (m : ℤ))
  exact agree_card _ _

/-- The tree may depend on both the set of pairs and the forbidden outputs. -/
theorem count_by_trees (n : ℕ)
    (trees : Finset (PairIndex n) → Finset (V n) → Inner.Tree (V n))
    (h : ∀ E B, (trees E B).region = Set.univ) :
    S n = ∑ E : Finset (PairIndex n), ∑ B : Finset (V n),
      (-1 : ℤ) ^ (E.card + B.card) *
        (Inner.evaluate (key E) (fun _ y => y ∉ B) (trees E B) ∅ (fun _ => false) : ℤ) := by
  rw [double_count]
  refine Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun B _ => ?_
  rw [Z_eq_evaluate E B (trees E B) (h E B)]

/-- The same specialization using the axis-by-axis recursion. -/
theorem Z_eq_cube (E : Finset (PairIndex n)) (B : Finset (V n))
    (K : List (Fin n)) (hK : ∀ i, i ∈ K) (x : V n) :
    Z E B =
      (Inner.evaluate (Inner.cell E) (fun _ y => y ∉ B) (Inner.cube K x) ∅ (fun _ => false) : ℤ) := by
  rw [← key_eq_cell]
  exact Z_eq_evaluate E B (Inner.cube K x) (Inner.cube_full K hK x)

/-- The splitting order can depend on E and B. Every input axis must occur. -/
theorem count_by_orders (n : ℕ)
    (order : Finset (PairIndex n) → Finset (V n) → List (Fin n))
    (h : ∀ E B i, i ∈ order E B) :
    S n = ∑ E : Finset (PairIndex n), ∑ B : Finset (V n),
      (-1 : ℤ) ^ (E.card + B.card) *
        (Inner.evaluate (Inner.cell E) (fun _ y => y ∉ B)
          (Inner.cube (order E B) (fun _ => false)) ∅ (fun _ => false) : ℤ) := by
  rw [double_count]
  refine Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun B _ => ?_
  rw [Z_eq_cube E B (order E B) (h E B) (fun _ => false)]

/-- A concrete formula depending on n alone, with the usual order of the coordinates. -/
theorem count_by_cube (n : ℕ) :
    S n = ∑ E : Finset (PairIndex n), ∑ B : Finset (V n),
      (-1 : ℤ) ^ (E.card + B.card) *
        (Inner.evaluate (Inner.cell E) (fun _ y => y ∉ B)
          (Inner.cube (List.finRange n) (fun _ => false)) ∅ (fun _ => false) : ℤ) :=
  count_by_orders n (fun _ _ => List.finRange n) (fun _ _ i => List.mem_finRange i)

end
end Q0011.Connect

#print axioms Q0011.Connect.key_injective
#print axioms Q0011.Connect.Z_eq_evaluate
#print axioms Q0011.Connect.count_by_trees
#print axioms Q0011.Connect.Z_eq_cube
#print axioms Q0011.Connect.count_by_orders
#print axioms Q0011.Connect.count_by_cube
