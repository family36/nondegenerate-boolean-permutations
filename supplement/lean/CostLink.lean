import Bound
import Size
import Connect

/-! One finite recursion with its value, call count, and product count.
This counts expansion of the defining sums, independently of any machine model. -/
noncomputable section
open scoped Classical
open Finset Outer

namespace Q0011.CostLink

structure Result where
  value : ℕ
  calls : ℕ
  products : ℕ

def join {T : Type} [Fintype T] (l r : T → Result) : Result where
  value := ∑ a, (l a).value * (r a).value
  calls := 1 + ∑ a, ((l a).calls + (r a).calls)
  products := ∑ a, (1 + (l a).products + (r a).products)

/-- Expand exactly the common-variable assignments of Inner.evaluate.
The same a and inherited bits are passed to both children. -/
def measured {X I W : Type} [Fintype I] [Fintype W]
    (key : I → X → W) (allow : X → (I → Bool) → Prop) :
    Inner.Tree X → Set W → (W → Bool) → Result
  | .tip x, D, b => ⟨Inner.scan key allow x D b, 1, 0⟩
  | .join s t, D, b =>
    let M := Inner.common key s.region t.region D
    join (fun a : Inner.Bits M => measured key allow s (D ∪ M) (Inner.paint b a))
         (fun a : Inner.Bits M => measured key allow t (D ∪ M) (Inner.paint b a))

theorem measured_value {X I W : Type} [Fintype I] [Fintype W]
    (key : I → X → W) (allow : X → (I → Bool) → Prop)
    (tree : Inner.Tree X) (D : Set W) (b : W → Bool) :
    (measured key allow tree D b).value = Inner.evaluate key allow tree D b := by
  induction tree generalizing D b with
  | tip => rfl
  | join s t ihs iht =>
    rw [measured, Inner.evaluate]
    simp only [join, ihs, iht]

def matchesCost (r : Result) (qs : List ℕ) : Prop :=
  r.calls = Bound.calls qs ∧ r.products = Bound.products qs

lemma join_cost {T : Type} {f : Fintype T} {l r : T → Result} {qs : List ℕ} {x : ℕ}
    (h : @Fintype.card T f = 2 ^ x) (hl : ∀ a, matchesCost (l a) qs)
    (hr : ∀ a, matchesCost (r a) qs) : matchesCost (@join T f l r) (x :: qs) := by
  let _inst := f
  constructor
  · change 1 + ∑ a, ((l a).calls + (r a).calls) = _
    simp only [fun a => (hl a).1, fun a => (hr a).1, sum_const, Nat.nsmul_eq_mul,
      card_univ, h, Bound.calls, two_mul]
  · change ∑ a, (1 + (l a).products + (r a).products) = _
    simp only [fun a => (hl a).2, fun a => (hr a).2, sum_const, Nat.nsmul_eq_mul,
      card_univ, h, Bound.products, two_mul, add_assoc]

section Widths
variable {I : Type} [Fintype I] [DecidableEq I]

/-- At a node with remaining coordinates K, these rows have not been assigned yet. -/
def freeRows (E : Finset (I × I)) (K : Finset I) : Finset I :=
  univ.filter fun i => Inner.ignored E i ⊆ K

lemma freeRows_univ (E : Finset (I × I)) : freeRows E univ = univ := by
  ext i
  simp [freeRows]

lemma freeRows_erase (E : Finset (I × I)) (K : Finset I) (j : I) :
    freeRows E (K.erase j) = Bound.rest (Inner.ignored E) (freeRows E K) j := by
  ext i
  simp only [freeRows, Bound.rest, mem_filter, mem_univ, true_and]
  constructor
  · intro hs
    exact ⟨fun _ hk => (mem_erase.mp (hs hk)).2,
      fun hi => (mem_erase.mp (hs hi)).1 rfl⟩
  · rintro ⟨hs, hn⟩ k hk
    exact mem_erase.mpr ⟨fun he => hn (he ▸ hk), hs hk⟩

theorem q_eq (E : Finset (I × I)) (K : List I) (j : I) (hn : K.Nodup) :
    Inner.q E K j = Bound.q (Inner.ignored E) K.toFinset (freeRows E K.toFinset) j := by
  have hs : ∀ i, i ∈ Bound.hit (Inner.ignored E) (freeRows E K.toFinset) j ↔
      Inner.ignored E i ⊆ K.toFinset ∧ (i, j) ∈ E := by
    simp [Bound.hit, freeRows]
  unfold Inner.q Inner.selectedSize Bound.q
  rw [Finset.sum_subtype _ hs, List.toFinset_card_of_nodup hn]

theorem common_card {E : Finset (I × I)} {K : List I} {j : I} {x : I → Bool}
    {D : Set (I × (I → Bool))} (h : Inner.coherent E (j :: K) x D) (hn : (j :: K).Nodup) :
    Fintype.card ↥(Inner.shared E K j x D) =
      Bound.q (Inner.ignored E) (j :: K).toFinset (freeRows E (j :: K).toFinset) j :=
  (Inner.shared_card h hn).trans (q_eq E _ _ hn)

def widths (E : Finset (I × I)) : List I → List ℕ
  | [] => []
  | j :: K => Inner.q E (j :: K) j :: widths E K

private lemma same_card {T : Type} {f g : Fintype T} {n : ℕ}
    (h : @Fintype.card T f = n) : @Fintype.card T g = n := by
  rw [Subsingleton.elim g f]
  exact h

/-- Recompute the two counts from the actual label sets at every node. -/
theorem measured_cube (E : Finset (I × I)) (allow : (I → Bool) → (I → Bool) → Prop)
    (K : List I) (x : I → Bool) (D : Set (I × (I → Bool))) (b : I × (I → Bool) → Bool)
    (h : Inner.coherent E K x D) (hn : K.Nodup) :
    matchesCost (measured (Inner.cell E) allow (Inner.cube K x) D b) (widths E K) := by
  induction K generalizing x D b with
  | nil => exact ⟨rfl, rfl⟩
  | cons j K ih =>
    obtain ⟨hj, ht⟩ := List.nodup_cons.mp hn
    rw [Inner.cube, measured, widths]
    refine join_cost ?_ ?_ ?_
    · exact same_card (Inner.branch_count h hn)
    · intro a
      exact ih _ _ _ (Inner.coherent_child hj h false) ht
    · intro a
      exact ih _ _ _ (Inner.coherent_child hj h true) ht

end Widths

section Order
variable {I : Type} [Fintype I] [LinearOrder I]

/-- Recover the actual axes of the deterministic schedule. -/
def axisOrder (E : Finset (I × I)) (K : Finset I) : List I :=
  if h : K.Nonempty then
    let j := Bound.leastAxis (Inner.ignored E) K (freeRows E K) h
    j :: axisOrder E (K.erase j)
  else []
termination_by K.card
decreasing_by exact card_erase_lt_of_mem (Bound.leastAxis_spec _ _ _ h).1

theorem order_spec (E : Finset (I × I)) (K : Finset I) :
    (axisOrder E K).Nodup ∧ (axisOrder E K).toFinset = K := by
  induction K using Finset.eraseInduction with
  | _ K ih =>
    rw [axisOrder]
    rcases K.eq_empty_or_nonempty with rfl | hn
    · simp
    rw [dite_eq_left hn]
    let j := Bound.leastAxis (Inner.ignored E) K (freeRows E K) hn
    have hj : j ∈ K := (Bound.leastAxis_spec _ _ _ hn).1
    obtain ⟨hd, hf⟩ := ih j hj
    have hnj : j ∉ axisOrder E (K.erase j) := by
      rw [← List.mem_toFinset, hf]
      exact notMem_erase _ _
    exact ⟨List.nodup_cons.mpr ⟨hnj, hd⟩, by
      change (j :: axisOrder E (K.erase j)).toFinset = K
      rw [List.toFinset_cons, hf, insert_erase hj]⟩

/-- The first chosen axis minimizes the actual shared-bit count,
breaking ties by the axis order. This applies recursively to every suffix. -/
theorem order_min (E : Finset (I × I)) (K : Finset I) (h : K.Nonempty) :
    ∃ j ∈ K, axisOrder E K = j :: axisOrder E (K.erase j) ∧ ∀ k ∈ K,
      Inner.q E (axisOrder E K) j ≤ Inner.q E (axisOrder E K) k ∧
      (Inner.q E (axisOrder E K) j = Inner.q E (axisOrder E K) k → j ≤ k) := by
  let j := Bound.leastAxis (Inner.ignored E) K (freeRows E K) h
  obtain ⟨hj, hm⟩ := Bound.leastAxis_spec (Inner.ignored E) K (freeRows E K) h
  refine ⟨j, hj, ?_, ?_⟩
  · rw [axisOrder, dite_eq_left h]
  · intro k hk
    obtain ⟨hd, hf⟩ := order_spec E K
    rw [q_eq E _ j hd, q_eq E _ k hd, hf]
    exact hm k hk

theorem widths_order (E : Finset (I × I)) (K : Finset I) :
    widths E (axisOrder E K) = Bound.greedy (Inner.ignored E) K (freeRows E K) := by
  induction K using Finset.eraseInduction with
  | _ K ih =>
    have hd := (order_spec E K).1
    have hf := (order_spec E K).2
    rw [Bound.greedy]
    rw [axisOrder] at hd hf ⊢
    rcases K.eq_empty_or_nonempty with rfl | hn
    · simp [widths]
    rw [dite_eq_left hn] at hd hf
    rw [dite_eq_left hn, dite_eq_left hn]
    let j := Bound.leastAxis (Inner.ignored E) K (freeRows E K) hn
    have hj : j ∈ K := (Bound.leastAxis_spec _ _ _ hn).1
    change widths E (j :: axisOrder E (K.erase j)) = _
    rw [widths, q_eq _ _ _ hd, hf, ih j hj, freeRows_erase]

end Order

section AllRoots
variable {n : ℕ}

def order (E : Finset (PairIndex n)) : List (Fin n) := axisOrder E univ

theorem complete (E : Finset (PairIndex n)) : ∀ i, i ∈ order E := by
  intro i
  rw [order, ← List.mem_toFinset, (order_spec E univ).2]
  exact mem_univ _

def run (E : Finset (PairIndex n)) (B : Finset (V n)) : Result :=
  measured (Inner.cell E) (fun _ y => y ∉ B)
    (Inner.cube (order E) (fun _ => false)) ∅ (fun _ => false)

theorem root_path (E : Finset (PairIndex n)) :
    n * (widths E (order E)).sum ≤
      (univ.filter fun i => 0 < (Inner.ignored E i).card).card * (2 ^ n - 1) := by
  have h := (Bound.path_bound (Bound.greedy_schedule (Inner.ignored E) univ univ)
    (fun i _ => subset_univ _)).2
  rw [order, widths_order, freeRows_univ]
  rw [card_univ, Fintype.card_fin] at h
  exact h

theorem run_value (E : Finset (PairIndex n)) (B : Finset (V n)) :
    ((run E B).value : ℤ) = Outer.Z E B := by
  rw [run, measured_value]
  exact (Connect.Z_eq_cube E B (order E) (complete E) (fun _ => false)).symm

theorem run_cost (E : Finset (PairIndex n)) (B : Finset (V n)) :
    matchesCost (run E B) (Bound.rootSchedule (Inner.ignored E, B)) := by
  have hw : widths E (order E) = Bound.rootSchedule (Inner.ignored E, B) := by
    rw [order, widths_order, freeRows_univ]
    rfl
  rw [← hw]
  exact measured_cube E (fun _ y => y ∉ B) (order E) (fun _ => false) ∅
    (fun _ => false) (Inner.coherent_root E (order E) (complete E) _)
    (order_spec E univ).1

theorem run_edges (E : Finset (PairIndex n)) (B : Finset (V n)) :
    (run E B).calls - 1 = 2 * (run E B).products := by
  obtain ⟨hc, hp⟩ := run_cost E B
  rw [hc, hp, Bound.calls_products, Nat.add_sub_cancel]

/-- Bijection between the two ways of indexing the outer sum. -/
def rowEquiv (n : ℕ) : Finset (PairIndex n) ≃ (Fin n → Finset (Fin n)) where
  toFun := Inner.ignored
  invFun J := univ.filter fun e => e.2 ∈ J e.1
  left_inv E := by
    ext ⟨i,j⟩
    simp
  right_inv J := by
    funext i
    ext j
    simp

lemma reindex (f : Bound.Root n → ℕ) :
    (∑ E : Finset (PairIndex n), ∑ B : Finset (V n), f (Inner.ignored E, B)) =
      ∑ p : Bound.Root n, f p := by
  rw [Fintype.sum_prod_type f]
  exact Fintype.sum_equiv (rowEquiv n) _ _ fun _ => rfl

/-- For the same recursion, identify the signed value and bound both work counts. -/
theorem count_and_work (hn : 0 < n) :
    Outer.S n = (∑ E : Finset (PairIndex n), ∑ B : Finset (V n),
      (-1 : ℤ) ^ (E.card + B.card) * ((run E B).value : ℤ)) ∧
    (∑ E : Finset (PairIndex n), ∑ B : Finset (V n), (run E B).calls) ≤
      (2 * 2 ^ n - 1) * 2 ^ (n ^ 2 + 2 * 2 ^ n - 1) ∧
    2 * (∑ E : Finset (PairIndex n), ∑ B : Finset (V n), (run E B).products) ≤
      (2 * 2 ^ n - 1) * 2 ^ (n ^ 2 + 2 * 2 ^ n - 1) := by
  constructor
  · simp only [run_value]
    exact Outer.double_count n
  · simp only [fun E B => (run_cost E B).1, fun E B => (run_cost E B).2]
    rw [reindex (fun p => Bound.calls (Bound.rootSchedule p)),
      reindex (fun p => Bound.products (Bound.rootSchedule p))]
    exact Bound.greedy_total_bound hn

end AllRoots

end Q0011.CostLink
end

#print axioms Q0011.CostLink.measured_value
#print axioms Q0011.CostLink.q_eq
#print axioms Q0011.CostLink.common_card
#print axioms Q0011.CostLink.measured_cube
#print axioms Q0011.CostLink.order_spec
#print axioms Q0011.CostLink.order_min
#print axioms Q0011.CostLink.widths_order
#print axioms Q0011.CostLink.root_path
#print axioms Q0011.CostLink.run_value
#print axioms Q0011.CostLink.run_cost
#print axioms Q0011.CostLink.run_edges
#print axioms Q0011.CostLink.reindex
#print axioms Q0011.CostLink.count_and_work
