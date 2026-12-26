import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum

/-!
The labelled binary counting problem (Sections 1 and 2).
All coordinates and both Boolean values retain their labels. No orbit quotient is taken.
-/

namespace Outer

open Finset
open scoped Classical
noncomputable section

/-- Size of the subtype, with the cast performed before any signed arithmetic. -/
def number {X : Type} [Fintype X] (p : X → Prop) : ℤ :=
  Fintype.card {x // p x}

theorem number_congr {X Y : Type} [Fintype X] [Fintype Y] {p : X → Prop} {q : Y → Prop}
    (e : {x // p x} ≃ {y // q y}) : number p = number q :=
  congrArg (fun m : ℕ => (m : ℤ)) (Fintype.card_congr e)

theorem number_eq_sum {X : Type} [Fintype X] (p : X → Prop) :
    number p = ∑ x, if p x then (1 : ℤ) else 0 := by
  rw [number, Fintype.card_subtype, Finset.sum_boole]

/-- Keep an extra predicate while excluding every bad event. -/
theorem sieve {X I : Type} [Fintype X] [Fintype I] (p : X → Prop) (bad : X → I → Prop) :
    number (fun x => p x ∧ ∀ i, ¬bad x i) =
      ∑ t : Finset I, (-1 : ℤ) ^ t.card * number (fun x => p x ∧ ∀ i ∈ t, bad x i) := by
  simp only [number_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm (γ := Finset I)]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hp : p x
  · have subsets : univ.filter (fun t : Finset I => ∀ i ∈ t, bad x i) =
        (univ.filter (bad x)).powerset := by
      ext t
      simp [Finset.subset_iff]
    simp only [hp, true_and, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, subsets, Finset.sum_powerset_neg_one_pow_card]
    simp [Finset.filter_eq_empty_iff]
  · simp [hp]

/-- Coordinates are numbered from zero. -/
abbrev V (n : ℕ) := Fin n → Bool

/-- An ordered pair consists of the output row first, the input direction second. -/
abbrev PairIndex (n : ℕ) := Fin n × Fin n

variable {n : ℕ}

/-- Flip exactly bit j, i.e. add the j-th unit vector componentwise modulo two. -/
def flip (j : Fin n) (x : V n) : V n :=
  fun k => if k = j then !(x k) else x k

/-- The witness may depend on both i and j. -/
def Depends (F : V n → V n) : Prop :=
  ∀ i j : Fin n, ∃ x : V n, F x i ≠ F (flip j x) i

/-- Original labelled permutation count, viewed in the integers. -/
def S (n : ℕ) : ℤ :=
  number (fun F : Equiv.Perm (V n) => Depends F)

/-- The missing-dependence event for one ordered pair. -/
def Missing (F : V n → V n) (e : PairIndex n) : Prop :=
  ∀ x : V n, F x e.1 = F (flip e.2 x) e.1

def Ignores (F : V n → V n) (E : Finset (PairIndex n)) : Prop :=
  ∀ e ∈ E, Missing F e

/-- The inner count ranges over all maps, without injectivity or surjectivity. -/
def Z (E : Finset (PairIndex n)) (B : Finset (V n)) : ℤ :=
  number (fun F : V n → V n => Ignores F E ∧ ∀ x, F x ∉ B)

theorem depends_iff (F : V n → V n) :
    Depends F ↔ ∀ e, ¬Missing F e := by
  simp [Depends, Missing, Prod.forall]

/-- Forgetting the inverse identifies the desired permutations with a subtype of maps. -/
def permEquiv (n : ℕ) :
    {F : Equiv.Perm (V n) // Depends F} ≃
    {F : V n → V n // Function.Surjective F ∧ ∀ e, ¬Missing F e} where
  toFun F := ⟨F.val, F.val.surjective, (depends_iff _).mp F.property⟩
  invFun F := ⟨Equiv.ofBijective F.val (Finite.surjective_iff_bijective.mp F.property.1),
    (depends_iff F.val).mpr F.property.2⟩
  left_inv _ := Subtype.ext (Equiv.ext (fun _ => rfl))
  right_inv _ := Subtype.ext rfl

/-- Exclude all unused outputs while keeping the missing-dependence constraints. -/
theorem constrained_count (E : Finset (PairIndex n)) :
    number (fun F : V n → V n => Function.Surjective F ∧ Ignores F E) =
      ∑ B : Finset (V n), (-1 : ℤ) ^ B.card * Z E B := by
  let unused := fun (F : V n → V n) (y : V n) => ¬ ∃ x, F x = y
  have hs : (fun F : V n → V n => Function.Surjective F ∧ Ignores F E) =
      (fun F => Ignores F E ∧ ∀ y, ¬unused F y) := by
    funext F
    simp [unused, Function.Surjective, and_comm]
  rw [hs, sieve]
  refine Finset.sum_congr rfl fun B _ => ?_
  have hb : (fun F : V n → V n => Ignores F E ∧ ∀ y ∈ B, unused F y) =
      (fun F => Ignores F E ∧ ∀ x, F x ∉ B) := by
    funext F
    apply propext
    constructor
    · exact fun h => ⟨h.1, fun x hx => h.2 _ hx ⟨x, rfl⟩⟩
    · exact fun h => ⟨h.1, fun y hy ⟨x, hxy⟩ => h.2 x (hxy.symm ▸ hy)⟩
  rw [hb, Z]

/-- Double inclusion-exclusion. Both sums include the empty and full sets. -/
theorem double_count (n : ℕ) :
    S n = ∑ E : Finset (PairIndex n), ∑ B : Finset (V n),
      (-1 : ℤ) ^ (E.card + B.card) * Z E B := by
  have hs : S n = number (fun F : V n → V n => Function.Surjective F ∧ ∀ e, ¬Missing F e) :=
    number_congr (permEquiv n)
  rw [hs, sieve]
  refine Finset.sum_congr rfl fun E _ => ?_
  change (-1 : ℤ) ^ E.card *
    number (fun F : V n → V n => Function.Surjective F ∧ Ignores F E) = _
  rw [constrained_count, Finset.mul_sum]
  simp only [pow_add, mul_assoc]

/-- A row is constant on a cube if it ignores every varying direction.
The induction removes one possible difference at a time. -/
theorem row_constant {E : Finset (PairIndex n)} {F : V n → V n}
    (h : Ignores F E) (i : Fin n) (x y : V n) (s : Finset (Fin n))
    (hs : ∀ j ∈ s, (i, j) ∈ E) (ha : ∀ j ∉ s, x j = y j) : F x i = F y i := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have he : x = y := funext fun k => ha k (notMem_empty k)
    rw [he]
  | @insert j s _ ih =>
    have ht : ∀ k ∈ s, (i, k) ∈ E := fun k hk => hs k (mem_insert_of_mem hk)
    have he : ∀ k ∉ s, k ≠ j → x k = y k := fun k hk hkj => ha k (by simp [hkj, hk])
    by_cases hj : x j = y j
    · apply ih x ht
      intro k hk
      by_cases hkj : k = j
      · exact hkj.symm ▸ hj
      · exact he k hk hkj
    · have hf : (!(x j)) = y j := Bool.not_eq_iff.mpr hj
      refine (h (i, j) (hs j (mem_insert_self j s)) x).trans (ih (flip j x) ht ?_)
      intro k hk
      by_cases hkj : k = j
      · subst k
        simpa [flip] using hf
      · simpa [flip, hkj] using he k hk hkj

/-- A table address keeps the output-row label, and clears just its ignored inputs. -/
def key (E : Finset (PairIndex n)) (i : Fin n) (x : V n) : Fin n × V n :=
  (i, fun j => if (i, j) ∈ E then false else x j)

theorem key_eq_iff (E : Finset (PairIndex n)) (i : Fin n) (x y : V n) :
    key E i x = key E i y ↔ ∀ j, (i, j) ∉ E → x j = y j := by
  constructor
  · intro he j hj
    simpa [key, hj] using congrFun (congrArg Prod.snd he) j
  · intro h
    refine Prod.ext rfl ?_
    funext j
    by_cases hj : (i, j) ∈ E
    · simp [key, hj]
    · simp [key, hj, h j hj]

/-- Only addresses occurring at the root carry bits.
The explicit difference by the empty set matches the live set at the root. -/
def active (E : Finset (PairIndex n)) : Set (Fin n × V n) :=
  {v | ∃ x ∈ (Set.univ : Set (V n)), ∃ i, key E i x = v} \ ∅

abbrev Table (E : Finset (PairIndex n)) := ↥(active E) → Bool

theorem key_active (E : Finset (PairIndex n)) (i : Fin n) (x : V n) :
    key E i x ∈ active E :=
  ⟨⟨x, Set.mem_univ x, i, rfl⟩, Set.notMem_empty _⟩

def evalTable (E : Finset (PairIndex n)) (a : Table E) (x : V n) : V n :=
  fun i => a ⟨key E i x, key_active E i x⟩

def toTable (E : Finset (PairIndex n)) (F : V n → V n) : Table E :=
  fun v => F v.val.2 v.val.1

theorem eval_ignores (E : Finset (PairIndex n)) (a : Table E) :
    Ignores (evalTable E a) E := by
  rintro ⟨i, j⟩ hij x
  apply congrArg a
  apply Subtype.ext
  apply (key_eq_iff E i x (flip j x)).mpr
  intro k hk
  have hkj : k ≠ j := fun h => hk (h.symm ▸ hij)
  simp [flip, hkj]

theorem eval_toTable {E : Finset (PairIndex n)} {F : V n → V n}
    (h : Ignores F E) : evalTable E (toTable E F) = F := by
  funext x i
  apply row_constant h i (key E i x).2 x (univ.filter fun j => (i, j) ∈ E)
  · intro j hj
    exact (mem_filter.mp hj).2
  · intro j hj
    have hab : (i, j) ∉ E := fun hmem => hj (mem_filter.mpr ⟨mem_univ _, hmem⟩)
    simp [key, hab]

theorem toTable_eval (E : Finset (PairIndex n)) (a : Table E) :
    toTable E (evalTable E a) = a := by
  funext v
  apply congrArg a
  apply Subtype.ext
  change key E v.val.1 v.val.2 = v.val
  obtain ⟨x, _, i, hi⟩ := v.property.1
  rw [← hi]
  apply (key_eq_iff E i _ _).mpr
  intro j hj
  simp [key, hj]

/-- Restricted maps and admissible tables are in bijection, for every E and B. -/
def tableEquiv (E : Finset (PairIndex n)) (B : Finset (V n)) :
    {F : V n → V n // Ignores F E ∧ ∀ x, F x ∉ B} ≃
    {a : Table E // ∀ x, evalTable E a x ∉ B} where
  toFun F := ⟨toTable E F.val, by rw [eval_toTable F.property.1]; exact F.property.2⟩
  invFun a := ⟨evalTable E a.val, eval_ignores E a.val, a.property⟩
  left_inv F := Subtype.ext (eval_toTable F.property.1)
  right_inv a := Subtype.ext (toTable_eval E a.val)

theorem Z_eq_tables (E : Finset (PairIndex n)) (B : Finset (V n)) :
    Z E B = number (fun a : Table E => ∀ x, evalTable E a x ∉ B) :=
  number_congr (tableEquiv E B)

theorem double_table_count (n : ℕ) :
    S n = ∑ E : Finset (PairIndex n), ∑ B : Finset (V n),
      (-1 : ℤ) ^ (E.card + B.card) *
        number (fun a : Table E => ∀ x, evalTable E a x ∉ B) := by
  simp only [double_count, Z_eq_tables]

end
end Outer

#print axioms Outer.double_count
#print axioms Outer.key_eq_iff
#print axioms Outer.Z_eq_tables
#print axioms Outer.double_table_count
