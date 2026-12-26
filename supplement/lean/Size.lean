import InnerCore

/-! Hypercube state invariants and exact branching. -/
noncomputable section
open scoped Classical

namespace Q0011.Inner
section Cube
variable {I : Type} [DecidableEq I]

def tableNumber {Y : Type} [Fintype Y] (p : Y → Prop) : ℕ :=
  Fintype.card {y // p y}

theorem evaluate_cube [Fintype I]
    (E : Finset (I × I)) (B : Finset (I → Bool))
    (K : List I) (hK : ∀ i, i ∈ K) (x : I → Bool) :
    evaluate (cell E) (fun _ y => y ∉ B) (cube K x) ∅ (fun _ => false) =
      tableNumber (fun a : Bits (live (cell E) Set.univ ∅) =>
        ∀ z, (fun i => a ⟨cell E i z, key_active (cell E) i z⟩) ∉ B) := by
  rw [evaluate_all (cell E) _ (cell_inj E) _ (cube_full K hK x)]
  have changeInst (Y : Type) (f g : Fintype Y) :
      @Fintype.card Y f = @Fintype.card Y g := by rw [Subsingleton.elim f g]
  unfold tableNumber
  apply changeInst

variable [Fintype I]

/-- Coordinates ignored by row i. -/
def ignored (E : Finset (I × I)) (i : I) : Finset I :=
  Finset.univ.filter fun j => (i, j) ∈ E

@[simp] theorem mem_ignored (E : Finset (I × I)) (i j : I) :
    j ∈ ignored E i ↔ (i, j) ∈ E := by simp [ignored]

/-- A row remains free precisely until an ignored coordinate has been split. -/
def coherent (E : Finset (I × I)) (K : List I) (x : I → Bool) (D : Set (I × (I → Bool))) :=
  ∀ v ∈ used (cell E) (cube K x).region, v ∉ D ↔ ignored E v.1 ⊆ K.toFinset

theorem coherent_root (E : Finset (I × I)) (K : List I) (hK : ∀ i, i ∈ K) (x : I → Bool) :
    coherent E K x ∅ := by
  intro v _
  exact ⟨fun _ i _ => List.mem_toFinset.mpr (hK i), fun _ => by simp⟩

def shared (E : Finset (I × I)) (K : List I) (j : I) (x : I → Bool)
    (D : Set (I × (I → Bool))) :=
  common (cell E) (cube K (put x j false)).region (cube K (put x j true)).region D

theorem coherent_child {E : Finset (I × I)} {K : List I} {j : I} (hj : j ∉ K)
    {x : I → Bool} {D : Set (I × (I → Bool))}
    (h : coherent E (j :: K) x D) (b : Bool) :
    coherent E K (put x j b) (D ∪ shared E K j x D) := by
  intro v hv
  have hp : v ∈ used (cell E) (cube (j :: K) x).region := by
    rw [cube, Tree.region, used_union]
    cases b
    · exact Or.inl hv
    · exact Or.inr hv
  have hm : v ∈ shared E K j x D ↔ v ∈ live (cell E) (cube (j :: K) x).region D ∧
      (v.1, j) ∈ E := cube_common E K j hj x D v
  constructor
  · intro hn k hk
    have hd : v ∉ D := fun hd => hn (Or.inl hd)
    have hk' := List.mem_toFinset.mp ((h v hp).mp hd hk)
    cases List.mem_cons.mp hk' with
    | inl e =>
      subst k
      exact False.elim (hn (Or.inr (hm.mpr ⟨⟨hp, hd⟩, (mem_ignored _ _ _).mp hk⟩)))
    | inr e => exact List.mem_toFinset.mpr e
  · intro hk
    have hd : v ∉ D := (h v hp).mpr (fun i hi => List.mem_toFinset.mpr
      (List.mem_cons.mpr (Or.inr (List.mem_toFinset.mp (hk hi)))))
    rintro (d|m)
    · exact hd d
    · exact hj (List.mem_toFinset.mp (hk ((mem_ignored _ _ _).mpr (hm.mp m).2)))

/-- Coordinates indexing the still-free entries for a single row. -/
def coords (E : Finset (I × I)) (K : List I) (i : I) : Finset I :=
  K.toFinset \ ignored E i

/-- For a row predicate p, a local variable is a free row satisfying p together
with a Boolean pattern on its visible coordinates. -/
abbrev Rows (E : Finset (I × I)) (K : List I) (p : I → Prop) :=
  {i : I // ignored E i ⊆ K.toFinset ∧ p i}

abbrev Slots (E : Finset (I × I)) (K : List I) (p : I → Prop) :=
  Σ i : Rows E K p, (↥(coords E K i.1) → Bool)

def selected (E : Finset (I × I)) (K : List I) (x : I → Bool)
    (D : Set (I × (I → Bool))) (p : I → Prop) : Set (I × (I → Bool)) :=
  {v | v ∈ live (cell E) (cube K x).region D ∧ p v.1}

/-- Extend a local pattern by the node's fixed input outside K. -/
def extend (E : Finset (I × I)) (K : List I) (x : I → Bool) (i : I)
    (a : ↥(coords E K i) → Bool) : I → Bool :=
  fun k => if h : k ∈ coords E K i then a ⟨k, h⟩ else x k

theorem extend_mem (E : Finset (I × I)) (K : List I) (x : I → Bool) (i : I)
    (a : ↥(coords E K i) → Bool) : extend E K x i a ∈ (cube K x).region := by
  rw [mem_cube]
  intro k hk
  have hk' : k ∉ coords E K i := fun h => hk (List.mem_toFinset.mp
    (Finset.mem_sdiff.mp h).1)
  simp [extend, hk']

theorem extend_value (E : Finset (I × I)) (K : List I) (x : I → Bool) (i : I)
    (a : ↥(coords E K i) → Bool) (k : ↥(coords E K i)) :
    (cell E i (extend E K x i a)).2 k.1 = a k := by
  have hn : (i, k.1) ∉ E := fun h => (Finset.mem_sdiff.mp k.2).2
    ((mem_ignored _ _ _).mpr h)
  simp [cell, hn, extend, k.2]

theorem extend_recover (E : Finset (I × I)) (K : List I) (x z : I → Bool) (i : I)
    (hz : z ∈ (cube K x).region) :
    cell E i (extend E K x i (fun k => (cell E i z).2 k.1)) = cell E i z := by
  refine Prod.ext ?_ ?_
  · rfl
  funext k
  by_cases h : (i, k) ∈ E
  · simp [cell, h]
  · by_cases hk : k ∈ K
    · have hk' : k ∈ coords E K i := Finset.mem_sdiff.mpr
        ⟨List.mem_toFinset.mpr hk, fun hi => h ((mem_ignored _ _ _).mp hi)⟩
      exact extend_value E K x i (fun k => (cell E i z).2 k.1) ⟨k,hk'⟩
    · have hk' : k ∉ coords E K i := fun h' => hk (List.mem_toFinset.mp
        (Finset.mem_sdiff.mp h').1)
      simp [cell, h, extend, hk', (mem_cube _ _ _).mp hz k hk]

/-- Exact identification of the local pattern representation with globally
labelled variables in the subtree. -/
def slotEquiv {E : Finset (I × I)} {K : List I} {x : I → Bool}
    {D : Set (I × (I → Bool))} (h : coherent E K x D) (p : I → Prop) :
    Slots E K p ≃ ↥(selected E K x D p) where
  toFun s :=
    let z := extend E K x s.1.1 s.2
    have hv : cell E s.1.1 z ∈ used (cell E) (cube K x).region :=
      ⟨z, extend_mem E K x _ s.2, s.1.1, rfl⟩
    ⟨_, ⟨hv, (h _ hv).mpr s.1.2.1⟩, s.1.2.2⟩
  invFun v :=
    ⟨⟨v.1.1, (h _ v.2.1.1).mp v.2.1.2, v.2.2⟩, fun k => v.1.2 k.1⟩
  left_inv := by
    rintro ⟨i, a⟩
    refine congrArg (fun t => Sigma.mk (β := fun i : Rows E K p => ↥(coords E K i.1) → Bool)
      i t) ?_
    funext k
    exact extend_value E K x i.1 a k
  right_inv := by
    rintro ⟨v, ⟨⟨z, hz, i, rfl⟩, hd⟩, hi⟩
    apply Subtype.ext
    exact extend_recover E K x z i hz

def selectedSize (E : Finset (I × I)) (K : List I) (p : I → Prop) : ℕ :=
  ∑ i : Rows E K p, 2 ^ (K.length - (ignored E i.1).card)

theorem selected_card {E : Finset (I × I)} {K : List I} {x : I → Bool}
    {D : Set (I × (I → Bool))} (h : coherent E K x D) (hn : K.Nodup) (p : I → Prop) :
    Fintype.card ↥(selected E K x D p) =
      selectedSize E K p := by
  unfold selectedSize
  calc
    _ = Fintype.card (Slots E K p) := Fintype.card_congr (slotEquiv h p).symm
    _ = _ := by
      rw [Fintype.card_sigma]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, coords,
        Finset.card_sdiff_of_subset i.2.1, List.toFinset_card_of_nodup hn]

/-- The sum q_j in the complexity estimate is literally the number of shared bits. -/
def q (E : Finset (I × I)) (K : List I) (j : I) : ℕ :=
  selectedSize E K (fun i => (i, j) ∈ E)

theorem shared_card {E : Finset (I × I)} {K : List I} {j : I} {x : I → Bool}
    {D : Set (I × (I → Bool))} (h : coherent E (j :: K) x D) (hn : (j :: K).Nodup) :
    Fintype.card ↥(shared E K j x D) = q E (j :: K) j := by
  have eq : shared E K j x D = selected E (j :: K) x D (fun i => (i, j) ∈ E) := by
    ext v
    exact cube_common E K j (List.nodup_cons.mp hn).1 x D v
  rw [eq]
  exact selected_card h hn (fun i => (i, j) ∈ E)

theorem branch_count {E : Finset (I × I)} {K : List I} {j : I} {x : I → Bool}
    {D : Set (I × (I → Bool))} (h : coherent E (j :: K) x D) (hn : (j :: K).Nodup) :
    Fintype.card (Bits (shared E K j x D)) = 2 ^ q E (j :: K) j := by
  unfold Bits
  rw [Fintype.card_fun, Fintype.card_bool, shared_card h hn]

end Cube

#print axioms evaluate_cube
#print axioms coherent_root
#print axioms coherent_child
#print axioms slotEquiv
#print axioms selected_card
#print axioms shared_card
#print axioms branch_count

end Q0011.Inner
end
