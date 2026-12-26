import Outer
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Sort

/-!
Recovery of all coefficients (Section 5).
The two output blocks are labelled. No quotient by row permutations is taken.
-/

namespace Coeff

open Outer Finset
open scoped Classical
noncomputable section

section Completion

variable {X Y Z : Type}

/-- Keep the first output block, in the order prescribed by the splitting. -/
def project (d : X ≃ Y × Z) (F : Equiv.Perm X) : X → Y :=
  fun x => (d (F x)).1

/-- The second block maps each individual fibre bijectively to Z. -/
def onFiber (d : X ≃ Y × Z) (f : X → Y) (F : Equiv.Perm X)
    (h : project d F = f) (y : Y) : {x // f x = y} ≃ Z where
  toFun x := (d (F x.val)).2
  invFun z := ⟨F.symm (d.symm (y, z)), by rw [← h]; simp [project]⟩
  left_inv x := by
    apply Subtype.ext
    have hp : (y, (d (F x.val)).2) = d (F x.val) :=
      Prod.ext ((congrFun h x.val).trans x.property).symm rfl
    change F.symm (d.symm (y, (d (F x.val)).2)) = x.val
    rw [hp, d.symm_apply_apply, F.symm_apply_apply]
  right_inv z := by simp

/-- Construct the permutation by assembling the independently chosen fibre bijections. -/
def completions (d : X ≃ Y × Z) (f : X → Y) :
    {F : Equiv.Perm X // project d F = f} ≃ (∀ y, {x // f x = y} ≃ Z) where
  toFun F := onFiber d f F.val F.property
  invFun e := ⟨((Equiv.sigmaFiberEquiv f).symm.trans
      (Equiv.sigmaEquivProdOfEquiv e)).trans d.symm, by
    funext x
    change (d (d.symm (f x, e (f x) ⟨x, rfl⟩))).1 = f x
    rw [d.apply_symm_apply]⟩
  left_inv F := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    apply d.injective
    change d (d.symm (f x, (d (F.val x)).2)) = d (F.val x)
    rw [d.apply_symm_apply]
    exact Prod.ext (congrFun F.property x).symm rfl
  right_inv e := by
    funext y
    apply Equiv.ext
    rintro ⟨x, rfl⟩
    change (d (d.symm (f x, e (f x) ⟨x, rfl⟩))).2 = _
    rw [d.apply_symm_apply]

variable [Fintype X] [Fintype Z] [DecidableEq Y]

def Balanced (m : ℕ) (f : X → Y) : Prop :=
  ∀ y, Fintype.card {x // f x = y} = m

theorem project_balanced (d : X ≃ Y × Z) (F : Equiv.Perm X) :
    Balanced (Fintype.card Z) (project d F) :=
  fun y => Fintype.card_congr (onFiber d _ F rfl y)

variable [Fintype Y] [DecidableEq X]

theorem completion_count (d : X ≃ Y × Z) (f : X → Y)
    (hf : Balanced (Fintype.card Z) f) :
    Fintype.card {F : Equiv.Perm X // project d F = f} =
      (Nat.factorial (Fintype.card Z)) ^ Fintype.card Y := by
  rw [Fintype.card_congr (completions d f), Fintype.card_pi]
  have h (y : Y) : Fintype.card ({x // f x = y} ≃ Z) = Nat.factorial (Fintype.card Z) := by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (hf y)), hf y]
  simp only [h, prod_const, card_univ]

/-- Group the permutations by the full ordered tuple of selected rows. -/
def groupByProjection (d : X ≃ Y × Z) (p : (X → Y) → Prop) :
    {F : Equiv.Perm X // p (project d F)} ≃
    Σ f : {f : X → Y // p f ∧ Balanced (Fintype.card Z) f},
      {F : Equiv.Perm X // project d F = f.val} where
  toFun F := ⟨⟨project d F.val, F.property, project_balanced d F.val⟩, F.val, rfl⟩
  invFun g := ⟨g.2.val, by rw [g.2.property]; exact g.1.property.1⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨f, _⟩, ⟨F, he⟩⟩
    change project d F = f at he
    subst f
    rfl

theorem projection_count (d : X ≃ Y × Z) (p : (X → Y) → Prop) :
    number (fun F => p (project d F)) =
      number (fun f => p f ∧ Balanced (Fintype.card Z) f) *
        (Nat.factorial (Fintype.card Z) : ℤ) ^ Fintype.card Y := by
  have h (f : {f : X → Y // p f ∧ Balanced (Fintype.card Z) f}) :=
    completion_count d f.val f.property.2
  unfold number
  rw [Fintype.card_congr (groupByProjection d p), Fintype.card_sigma]
  simp only [h, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, Nat.cast_mul, Nat.cast_pow]
  congr 3
  exact Subsingleton.elim _ _

end Completion

variable {n k : ℕ}

/-- Assign the selected rows in increasing order. The remaining rows keep their labels. -/
def splitRows (R : Finset (Fin n)) (hk : R.card = k) :
    V n ≃ V k × ({i : Fin n // i ∉ R} → Bool) :=
  (Equiv.piEquivPiSubtypeProd (fun i => i ∈ R) (fun _ => Bool)).trans
    (Equiv.prodCongr (Equiv.arrowCongr (R.orderIsoOfFin hk).toEquiv.symm
      (Equiv.refl Bool)) (Equiv.refl _))

theorem project_apply (R : Finset (Fin n)) (hk : R.card = k)
    (F : Equiv.Perm (V n)) (x : V n) (i : Fin k) :
    project (splitRows R hk) F x i = F x (R.orderIsoOfFin hk i).val :=
  rfl

theorem tail_card (R : Finset (Fin n)) (hk : R.card = k) :
    Fintype.card ({i : Fin n // i ∉ R} → Bool) = 2 ^ (n - k) := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
    Fintype.card_fin, Fintype.card_coe, hk]

theorem vector_card (k : ℕ) : Fintype.card (V k) = 2 ^ k := by
  unfold V
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- The common factor for one ordered balanced tuple, with k = 0 and k = n allowed. -/
theorem binary_completion_count (R : Finset (Fin n)) (hk : R.card = k)
    (f : V n → V k) (hf : Balanced (2 ^ (n - k)) f) :
    Fintype.card {F : Equiv.Perm (V n) // project (splitRows R hk) F = f} =
      (Nat.factorial (2 ^ (n - k))) ^ (2 ^ k) := by
  have h := completion_count (splitRows R hk) f (by rw [tail_card R hk]; exact hf)
  rw [tail_card R hk, vector_card] at h
  exact h

def Degenerate (f : V n → V k) : Prop :=
  ∀ i : Fin k, ∃ j : Fin n, ∀ x : V n, f x i = f (flip j x) i

/-- Cⁿ(k) in the hand proof. -/
def C (n k : ℕ) : ℤ :=
  number (fun f : V n → V k => Degenerate f ∧ Balanced (2 ^ (n - k)) f)

def rowsBad (R : Finset (Fin n)) (F : Equiv.Perm (V n)) : Prop :=
  ∀ i ∈ R, ∃ j, Missing F (i, j)

theorem rows_iff (R : Finset (Fin n)) (hk : R.card = k) (F : Equiv.Perm (V n)) :
    rowsBad R F ↔ Degenerate (project (splitRows R hk) F) := by
  constructor
  · intro h i
    exact h _ (R.orderIsoOfFin hk i).property
  · intro h i hi
    obtain ⟨l, hl⟩ := (R.orderIsoOfFin hk).surjective ⟨i, hi⟩
    have hh : ∃ j, Missing F ((R.orderIsoOfFin hk l).val, j) := h l
    rw [hl] at hh
    exact hh

theorem selected_count (R : Finset (Fin n)) (hk : R.card = k) :
    number (rowsBad R) = C n k * (Nat.factorial (2 ^ (n - k)) : ℤ) ^ (2 ^ k) := by
  have hp : rowsBad R = fun F => Degenerate (project (splitRows R hk) F) :=
    funext fun F => propext (rows_iff R hk F)
  rw [hp, projection_count, tail_card R hk, vector_card, C]

section RowSieve

variable {I J : Type} [DecidableEq J]

/-- Equality of all sums on principal lower sets determines each individual summand. -/
private theorem powerset_unique (f g : Finset J → ℤ)
    (h : ∀ R : Finset J, ∑ T ∈ R.powerset, f T = ∑ T ∈ R.powerset, g T)
    (R : Finset J) : f R = g R := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    have hs : ∑ T ∈ R.ssubsets, f T = ∑ T ∈ R.ssubsets, g T :=
      sum_congr rfl fun T hT => ih T (mem_ssubsets.mp hT)
    have hr : R ∈ R.powerset := mem_powerset.mpr (Subset.rfl)
    have hh := h R
    rw [← add_sum_erase _ f hr, ← add_sum_erase _ g hr] at hh
    unfold ssubsets at hs
    rw [hs] at hh
    exact add_right_cancel hh

/-- Group the alternating signs of subsets of A by their exact image under ρ.
For a fixed permutation, A is the set of all missing pairs and ρ is the row label. -/
theorem image_weight (A : Finset I) (ρ : I → J) (R : Finset J) :
    (∑ E ∈ A.powerset with E.image ρ = R, (-1 : ℤ) ^ E.card) =
      if R ⊆ A.image ρ then (-1 : ℤ) ^ R.card else 0 := by
  refine powerset_unique
    (fun T => ∑ E ∈ A.powerset with E.image ρ = T, (-1 : ℤ) ^ E.card)
    (fun T => if T ⊆ A.image ρ then (-1 : ℤ) ^ T.card else 0) ?_ R
  intro S
  let B := A.filter (fun i => ρ i ∈ S)
  have h₁ : (A.powerset.filter (fun E => E.image ρ ∈ S.powerset)) = B.powerset := by
    ext E
    simp only [mem_filter, mem_powerset, image_subset_iff]
    constructor
    · exact fun h i hi => mem_filter.mpr ⟨h.1 hi, h.2 i hi⟩
    · exact fun h => ⟨fun _ hi => (mem_filter.mp (h hi)).1,
        fun _ hi => (mem_filter.mp (h hi)).2⟩
  have h₂ : S.powerset.filter (fun T => T ⊆ A.image ρ) = (B.image ρ).powerset := by
    ext T
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨hS, hA⟩ j hj
      have hSj := hS hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp (hA hj)
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, hSj⟩, rfl⟩
    · intro h
      refine ⟨?_, Subset.trans h (image_subset_image (filter_subset _ _))⟩
      intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp (h hj)
      exact (mem_filter.mp hi).2
  rw [sum_fiberwise_eq_sum_filter A.powerset S.powerset (fun E => E.image ρ),
    ← sum_filter, h₁, h₂, sum_powerset_neg_one_pow_card, sum_powerset_neg_one_pow_card]
  simp only [image_eq_empty]

theorem shifted_weight (A : Finset I) (ρ : I → J) (R : Finset J) :
    (∑ E ∈ A.powerset with E.image ρ = R, (-1 : ℤ) ^ (E.card - R.card)) =
      if R ⊆ A.image ρ then 1 else 0 := by
  have hs : (-1 : ℤ) ^ R.card * (-1 : ℤ) ^ R.card = 1 := by
    rw [← mul_pow]
    simp
  calc
    _ = (∑ E ∈ A.powerset with E.image ρ = R, (-1 : ℤ) ^ E.card) *
          (-1 : ℤ) ^ R.card := by
      rw [sum_mul]
      refine sum_congr rfl fun E hE => ?_
      have hle : R.card ≤ E.card := by rw [← (mem_filter.mp hE).2]; exact card_image_le
      calc
        _ = (-1 : ℤ) ^ (E.card - R.card) *
              ((-1 : ℤ) ^ R.card * (-1 : ℤ) ^ R.card) := by rw [hs, mul_one]
        _ = _ := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    _ = _ := by rw [image_weight, ite_mul, hs, zero_mul]

end RowSieve

def rows (E : Finset (PairIndex n)) : Finset (Fin n) := E.image Prod.fst

/-- The same signed inner sum as in (3). -/
def nu (E : Finset (PairIndex n)) : ℤ :=
  ∑ B : Finset (V n), (-1 : ℤ) ^ B.card * Outer.Z E B

theorem nu_eq (E : Finset (PairIndex n)) :
    nu E = number (fun F : Equiv.Perm (V n) => Ignores F E) := by
  unfold nu
  rw [← constrained_count]
  apply number_congr
  exact {
    toFun := fun F => ⟨Equiv.ofBijective F.val (Finite.surjective_iff_bijective.mp
      F.property.1), F.property.2⟩
    invFun := fun F => ⟨F.val, F.val.surjective, F.property⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext (Equiv.ext fun _ => rfl)
  }

theorem rows_sum (R : Finset (Fin n)) :
    (∑ E : Finset (PairIndex n) with rows E = R,
      (-1 : ℤ) ^ (E.card - R.card) * nu E) = number (rowsBad R) := by
  simp only [nu_eq, number_eq_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun F _ => ?_
  let A := univ.filter (Missing F)
  have hA : (univ.filter (fun E : Finset (PairIndex n) => rows E = R)).filter
      (fun E => Ignores F E) = A.powerset.filter (fun E => E.image Prod.fst = R) := by
    ext E
    rw [mem_filter, mem_filter, mem_filter]
    simp [A, rows, Ignores, subset_iff, and_comm]
  have hr : rowsBad R F ↔ R ⊆ A.image Prod.fst := by
    constructor
    · intro h i hi
      obtain ⟨j, hj⟩ := h i hi
      exact mem_image.mpr ⟨(i,j), mem_filter.mpr ⟨mem_univ _, hj⟩, rfl⟩
    · intro h i hi
      obtain ⟨⟨a,b⟩, hab, he⟩ := mem_image.mp (h hi)
      change a = i at he
      subst a
      exact ⟨b, (mem_filter.mp hab).2⟩
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, hA, shifted_weight, hr]
  by_cases h : R ⊆ A.image Prod.fst <;> simp [h]

def T (n k : ℕ) : ℤ :=
  ∑ E : Finset (PairIndex n) with (rows E).card = k, (-1 : ℤ) ^ (E.card - k) * nu E

/-- Formula (10) as a product identity, with the labelled row choices counted once. -/
theorem coefficient (n k : ℕ) :
    T n k = C n k * ((Nat.choose n k : ℤ) * (Nat.factorial (2 ^ (n - k)) : ℤ) ^ (2 ^ k)) := by
  let L := (univ : Finset (Fin n)).powersetCard k
  let a := fun E : Finset (PairIndex n) => (-1 : ℤ) ^ (E.card - k) * nu E
  have hL (E : Finset (PairIndex n)) : rows E ∈ L ↔ (rows E).card = k := by
    simp [L]
  have h := sum_fiberwise_eq_sum_filter univ L rows a
  simp only [hL] at h
  calc
    T n k = ∑ R ∈ L, ∑ E : Finset (PairIndex n) with rows E = R, a E := h.symm
    _ = ∑ _R ∈ L, C n k * (Nat.factorial (2 ^ (n - k)) : ℤ) ^ (2 ^ k) := by
      refine sum_congr rfl fun R hR => ?_
      have hk := (mem_powersetCard.mp hR).2
      rw [← selected_count R hk, ← rows_sum R, hk]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, mul_left_comm]
      simp [L]

theorem denominator_ne_zero (hk : k ≤ n) :
    (Nat.choose n k : ℤ) * (Nat.factorial (2 ^ (n - k)) : ℤ) ^ (2 ^ k) ≠ 0 :=
  mul_ne_zero (Int.ofNat_ne_zero.mpr (Nat.choose_ne_zero hk))
    (pow_ne_zero _ (Int.ofNat_ne_zero.mpr (Nat.factorial_ne_zero _)))

theorem coefficient_dvd (n k : ℕ) :
    (Nat.choose n k : ℤ) * (Nat.factorial (2 ^ (n - k)) : ℤ) ^ (2 ^ k) ∣ T n k :=
  ⟨C n k, (coefficient n k).trans (mul_comm _ _)⟩

/-- Exact integer division in (10). -/
theorem coefficient_div (hk : k ≤ n) :
    C n k = T n k / ((Nat.choose n k : ℤ) * (Nat.factorial (2 ^ (n - k)) : ℤ) ^ (2 ^ k)) := by
  rw [coefficient, mul_comm (C n k), Int.mul_ediv_cancel_left _ (denominator_ne_zero hk)]

theorem T_zero (n : ℕ) : T n 0 = Nat.factorial (2 ^ n) := by
  have h : rowsBad (∅ : Finset (Fin n)) = fun _ => True := by
    funext F
    simp [rowsBad]
  have h₀ := selected_count (k := 0) (∅ : Finset (Fin n)) rfl
  rw [h, number, Fintype.card_subtype_true, Fintype.card_perm, vector_card] at h₀
  rw [coefficient]
  simpa using h₀.symm

theorem C_zero (n : ℕ) : C n 0 = 1 := by
  apply mul_right_cancel₀ (denominator_ne_zero (Nat.zero_le n))
  rw [← coefficient, T_zero]
  simp

theorem T_all (n : ℕ) : T n n = C n n := by
  simp [coefficient]

/-- Regroup the original signed sum by the number of represented rows. -/
theorem S_sum (n : ℕ) : S n = ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * T n k := by
  have hS : S n = ∑ E : Finset (PairIndex n), (-1 : ℤ) ^ E.card * nu E := by
    rw [double_count]
    simp only [nu, mul_sum, pow_add, mul_assoc]
  have h : ∀ E ∈ (univ : Finset (Finset (PairIndex n))), (rows E).card ∈ range (n + 1) :=
    fun E _ => mem_range.mpr (Nat.lt_succ_of_le (card_finset_fin_le (rows E)))
  rw [hS, ← sum_fiberwise_of_maps_to (g := fun E => (rows E).card) h]
  refine sum_congr rfl fun k _ => ?_
  rw [T, mul_sum]
  refine sum_congr rfl fun E hE => ?_
  have hle : k ≤ E.card := by rw [← (mem_filter.mp hE).2]; exact card_image_le
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]

end
end Coeff

#print axioms Coeff.completion_count
#print axioms Coeff.project_apply
#print axioms Coeff.binary_completion_count
#print axioms Coeff.selected_count
#print axioms Coeff.rows_sum
#print axioms Coeff.coefficient
#print axioms Coeff.coefficient_dvd
#print axioms Coeff.coefficient_div
#print axioms Coeff.T_zero
#print axioms Coeff.C_zero
#print axioms Coeff.T_all
#print axioms Coeff.S_sum
