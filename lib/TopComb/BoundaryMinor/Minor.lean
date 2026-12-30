module

public import TopComb.BoundaryMinor.Chains
public import TopComb.Simplicial.Homology.Bridge
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Field.ZMod

/-!
# Boundaries of simplices as homological minors

A homological minor `K → S` of face families (`TopComb.BoundaryMinor.MinorMap`) is a chain map of
the augmented chains with coefficients in `ZMod 2` that preserves the augmentation, maps every face
of `K` with `n` vertices to a chain on faces of `S` with `n` vertices, and maps disjoint faces to
chains with disjoint supports.

## Main results

* `TopComb.BoundaryMinor.nonzero_cycle_canonical_boundary_minor`: if a complex has a nonzero cycle
  on its faces with `d + 1` vertices, then the boundary of the simplex on `Fin (d + 2)` is a
  homological minor of it.
* `TopComb.BoundaryMinor.hereditary_hZero_of_forbidden`,
  `TopComb.BoundaryMinor.hereditary_hZero_of_forbidden_subcomplex`: if the boundary of the
  `(d + 1)`-simplex, or a subcomplex of it, is not a homological minor of a complex, then every
  subcomplex has zero homology in the degrees `q ≥ d`.
* `TopComb.BoundaryMinor.singular_homology_zero_of_forbidden`: the same for the singular homology
  of the geometric realization.
* `TopComb.BoundaryMinor.hereditary_hZero_over_extension`: the same over every extension field of
  `ZMod 2`.
-/

@[expose] public section

noncomputable section

open Finset Finsupp
open TopComb.SetChain
open CategoryTheory

namespace TopComb.BoundaryMinor

variable {α : Type*} [LinearOrder α] [Fintype α]

/-! ### Augmentation-preserving chain maps with disjoint supports -/

/-- A homological minor `K → S` of two face families, given on the augmented ordered simplicial
chains with coefficients in `ZMod 2`. The conditions on the faces imply the chain-map and grading
conditions on all chains supported on the source. -/
structure MinorMap {β : Type*} [LinearOrder β] (K : Set (Finset β))
    (S : Set (Finset α)) where
  /-- The linear map of chains. -/
  map : Ch β →ₗ[F] Ch α
  /-- The augmentation is preserved. -/
  augmented : map (e ∅) = e ∅
  /-- A face with `n` vertices goes to a chain on faces of `S` with `n` vertices. -/
  graded : ∀ s ∈ K, supp F S s.card (map (e s))
  /-- The map commutes with the boundary on the faces of `K`. -/
  chain : ∀ s ∈ K, bd F (map (e s)) = map (bd F (e s))
  /-- Disjoint faces go to chains with disjoint supports. -/
  separated : ∀ s ∈ K, ∀ t ∈ K, Disjoint s t →
    ∀ u v, map (e s) u ≠ 0 → map (e t) v ≠ 0 → Disjoint u v

/-- `K` is a homological minor of `S`. -/
def HasMinor {β : Type*} [LinearOrder β] (K : Set (Finset β)) (S : Set (Finset α)) : Prop :=
  Nonempty (MinorMap K S)

/-- Old vertices in the source simplex. -/
def oldV : α ↪ α ⊕ₗ Unit :=
  ⟨fun v => toLex (Sum.inl v),fun _ _ h => Sum.inl_injective (toLex.injective h)⟩

/-- The extra vertex of the source simplex. -/
def newV : α ⊕ₗ Unit := toLex (Sum.inr ())

omit [LinearOrder α] [Fintype α] in
theorem oldV_ne_newV (v : α) : oldV v ≠ (newV : α ⊕ₗ Unit) :=
  fun h => Sum.inl_ne_inr (toLex.injective h)

omit [LinearOrder α] [Fintype α] in
theorem vertex_cases (v : α ⊕ₗ Unit) :
    (∃ x, v = oldV x) ∨ v = newV := by
  rcases h : ofLex v with x | j
  · exact Or.inl ⟨x,by change v = toLex (Sum.inl x); rw [← h,toLex_ofLex]⟩
  · cases j
    exact Or.inr (by rw [newV,← h,toLex_ofLex])

/-- A face of the source simplex without the extra vertex. -/
def oldFace (T : Finset α) : Finset (α ⊕ₗ Unit) := T.map oldV

/-- A face of the source simplex with the extra vertex. -/
def newFace (T : Finset α) : Finset (α ⊕ₗ Unit) := insert newV (oldFace T)

/-- The old vertices of a face of the source simplex. -/
def oldPart (s : Finset (α ⊕ₗ Unit)) : Finset α := univ.filter fun v => oldV v ∈ s

omit [LinearOrder α] [Fintype α] in
@[simp] theorem oldV_mem_oldFace {T : Finset α} {v : α} :
    oldV v ∈ oldFace T ↔ v ∈ T := by simp [oldFace]
omit [LinearOrder α] [Fintype α] in
@[simp] theorem newV_notMem_oldFace (T : Finset α) : newV ∉ oldFace T := by
  simp [oldFace,mem_map,oldV_ne_newV]
omit [Fintype α] in
@[simp] theorem oldV_mem_newFace {T : Finset α} {v : α} :
    oldV v ∈ newFace T ↔ v ∈ T := by simp [newFace,oldV_ne_newV]
omit [Fintype α] in
@[simp] theorem newV_mem_newFace (T : Finset α) : newV ∈ newFace T := mem_insert_self _ _

@[simp] theorem oldPart_oldFace (T : Finset α) : oldPart (oldFace T) = T := by ext; simp [oldPart]
@[simp] theorem oldPart_newFace (T : Finset α) : oldPart (newFace T) = T := by ext; simp [oldPart]

theorem face_cases (s : Finset (α ⊕ₗ Unit)) :
    s = oldFace (oldPart s) ∨ s = newFace (oldPart s) := by
  by_cases h : newV ∈ s
  · right
    ext x
    rcases vertex_cases x with ⟨v,rfl⟩ | rfl <;> simp [oldPart,h]
  · left
    ext x
    rcases vertex_cases x with ⟨v,rfl⟩ | rfl <;> simp [oldPart,h]

omit [LinearOrder α] [Fintype α] in
@[simp] theorem card_oldFace (T : Finset α) : (oldFace T).card = T.card := card_map _
omit [Fintype α] in
@[simp] theorem card_newFace (T : Finset α) : (newFace T).card = T.card+1 :=
  (card_insert_of_notMem (newV_notMem_oldFace T)).trans (by rw [card_oldFace])

/-- The boundary of the simplex on `σ` and the extra vertex. -/
def boundaryFaces (σ : Finset α) : Set (Finset (α ⊕ₗ Unit)) :=
  {s | s ⊂ newFace σ}

omit [Fintype α] in
theorem oldFace_mem {σ T : Finset α} : oldFace T ∈ boundaryFaces σ ↔ T ⊆ σ := by
  change oldFace T ⊂ newFace σ ↔ T ⊆ σ
  constructor
  · intro h x hx
    exact oldV_mem_newFace.mp (h.le (oldV_mem_oldFace.mpr hx))
  · intro h
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨?_,?_⟩
    · intro x hx
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
      exact oldV_mem_newFace.mpr (h hv)
    · intro heq
      exact newV_notMem_oldFace T (by rw [heq]; exact newV_mem_newFace σ)

theorem newFace_mem {σ T : Finset α} : newFace T ∈ boundaryFaces σ ↔ T ⊂ σ := by
  change newFace T ⊂ newFace σ ↔ T ⊂ σ
  constructor
  · intro h
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun x hx => oldV_mem_newFace.mp (h.le (oldV_mem_newFace.mpr hx)),?_⟩
    intro h'
    exact (Finset.ssubset_iff_subset_ne.mp h).2 (congrArg newFace h')
  · intro h
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨?_,?_⟩
    · intro x hx
      rcases vertex_cases x with ⟨v,rfl⟩ | rfl
      · exact oldV_mem_newFace.mpr (h.le (oldV_mem_newFace.mp hx))
      · exact newV_mem_newFace _
    · intro heq
      exact (Finset.ssubset_iff_subset_ne.mp h).2 (by simpa using congrArg oldPart heq)

omit [Fintype α] in
theorem bd_e_oldFace (T : Finset α) :
    bd F (e (oldFace T)) = ∑ v ∈ T, e (oldFace (T.erase v)) := by
  rw [bd_e]
  unfold oldFace
  rw [sum_map]
  apply sum_congr rfl
  intro v hv
  apply congrArg e
  ext x
  rcases vertex_cases x with ⟨a,rfl⟩ | rfl
  · change oldV a ∈ (oldFace T).erase (oldV v) ↔ oldV a ∈ oldFace (T.erase v)
    simp [mem_erase]
  · change newV ∈ (oldFace T).erase (oldV v) ↔ newV ∈ oldFace (T.erase v)
    simp [mem_erase]

omit [Fintype α] in
theorem bd_e_newFace (T : Finset α) :
    bd F (e (newFace T)) = e (oldFace T) + ∑ v ∈ T, e (newFace (T.erase v)) := by
  rw [bd_e]
  change (∑ v ∈ insert newV (oldFace T), e ((insert newV (oldFace T)).erase v)) = _
  rw [sum_insert (newV_notMem_oldFace T)]
  congr 1
  · rw [erase_insert (newV_notMem_oldFace T)]
  · unfold oldFace
    rw [sum_map]
    apply sum_congr rfl
    intro v hv
    apply congrArg e
    ext x
    rcases vertex_cases x with ⟨a,rfl⟩ | rfl
    · change oldV a ∈ (newFace T).erase (oldV v) ↔ oldV a ∈ newFace (T.erase v)
      simp [mem_erase]
    · change newV ∈ (newFace T).erase (oldV v) ↔ newV ∈ newFace (T.erase v)
      simp [mem_erase,(oldV_ne_newV v).symm]

/-- The image of the face through the extra vertex with old part `T`. -/
def extraImage (σ : Finset α) (a : α) (z : Ch α) (T : Finset α) : Ch α :=
  if a ∈ T then fMixed σ a z (T.erase a) else fSimple σ a z T

omit [Fintype α] in
theorem erase_ssub_of_ssub {σ T : Finset α} {a : α} (ha : a ∈ σ) (hT : T ⊂ σ) (h : a ∈ T) :
    T.erase a ⊂ σ.erase a := by
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_,?_⟩
  · intro v hv
    obtain ⟨hn,hv⟩ := mem_erase.mp hv
    exact mem_erase.mpr ⟨hn,hT.le hv⟩
  · intro heq
    exact (Finset.ssubset_iff_subset_ne.mp hT).2 (by
      rw [← insert_erase h, ← insert_erase ha,heq])

theorem extraImage_support {S : Set (Finset α)}
    (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S)
    {σ : Finset α} {a : α} (ha : a ∈ σ) {z : Ch α} (hz : supp F S σ.card z)
    {T : Finset α} (hT : T ⊂ σ) {u : Finset α} (hu : extraImage σ a z T u ≠ 0) :
    u ∈ S ∧ u.card = T.card+1 ∧ u ∩ σ ⊆ T := by
  unfold extraImage at hu
  split_ifs at hu with h
  · obtain ⟨h1,h2,h3⟩ := fMixed_support hS ha hz (erase_ssub_of_ssub ha hT h) hu
    rw [insert_erase h] at h3
    have hcard := card_erase_of_mem h
    have hpos := card_pos.mpr ⟨a,h⟩
    exact ⟨h1,by omega,h3⟩
  · exact fSimple_support hS ha hz (fun v hv =>
      mem_erase.mpr ⟨fun hn => h (hn ▸ hv),hT.le hv⟩) hu

theorem extraImage_bd {σ : Finset α} {a : α} {z : Ch α}
    (ha : a ∈ σ) (hz : bd F z = 0) (htop : cut σ σ z = e ∅)
    {T : Finset α} (hT : T ⊂ σ) :
    bd F (extraImage σ a z T) = e T + ∑ v ∈ T, extraImage σ a z (T.erase v) := by
  by_cases h : a ∈ T
  · rw [extraImage,ite_eq_left h,fMixed_bd ha hz htop (erase_ssub_of_ssub ha hT h),insert_erase h]
    have hsum : (∑ v ∈ T, extraImage σ a z (T.erase v)) =
        fSimple σ a z (T.erase a) + ∑ v ∈ T.erase a, fMixed σ a z ((T.erase a).erase v) := by
      calc
        (∑ v ∈ T, extraImage σ a z (T.erase v)) =
            ∑ v ∈ insert a (T.erase a), extraImage σ a z (T.erase v) := by rw [insert_erase h]
        _ = _ := ?_
      rw [sum_insert (notMem_erase a T)]
      congr 1
      · simp [extraImage]
      · apply sum_congr rfl
        intro v hv
        have ha' : a ∈ T.erase v := mem_erase.mpr ⟨(mem_erase.mp hv).1.symm,h⟩
        rw [extraImage,ite_eq_left ha',erase_right_comm]
    rw [hsum]
    abel
  · have hs : T ⊆ σ.erase a := fun v hv =>
      mem_erase.mpr ⟨fun hn => h (hn ▸ hv),hT.le hv⟩
    rw [extraImage,ite_eq_right h,fSimple_bd ha hz htop hs]
    congr 1
    apply sum_congr rfl
    intro v hv
    rw [extraImage,ite_eq_right (fun hh => h (mem_of_mem_erase hh))]

/-- The chain map from the boundary of the simplex on `σ` and the extra vertex. -/
def boundaryMap (σ : Finset α) (a : α) (z : Ch α) : Ch (α ⊕ₗ Unit) →ₗ[F] Ch α :=
  Finsupp.linearCombination F (fun s =>
    if newV ∈ s then extraImage σ a z (oldPart s) else e (oldPart s))

@[simp] theorem boundaryMap_old (σ : Finset α) (a : α) (z : Ch α) (T : Finset α) :
    boundaryMap σ a z (e (oldFace T)) = e T := by
  simp [boundaryMap,e,Finsupp.linearCombination_single,newV_notMem_oldFace]

@[simp] theorem boundaryMap_new (σ : Finset α) (a : α) (z : Ch α) (T : Finset α) :
    boundaryMap σ a z (e (newFace T)) = extraImage σ a z T := by
  simp [boundaryMap,e,Finsupp.linearCombination_single,newV_mem_newFace]

theorem boundaryMap_graded {σ : Finset α} {a : α} {z : Ch α} {S : Set (Finset α)}
    (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (ha : a ∈ σ) (hσS : σ ∈ S)
    (hz : supp F S σ.card z) (s : Finset (α ⊕ₗ Unit)) (hs : s ∈ boundaryFaces σ) :
    supp F S s.card (boundaryMap σ a z (e s)) := by
  rcases face_cases s with h | h
  · generalize hT : oldPart s = T at h
    subst s
    rw [boundaryMap_old,card_oldFace,supp_iff]
    intro u hu
    have heq : u = T := by by_contra hn; exact hu (by simp [e,Ne.symm hn])
    subst u
    exact ⟨hS σ hσS _ (oldFace_mem.mp hs),rfl⟩
  · generalize hT : oldPart s = T at h
    subst s
    rw [boundaryMap_new,card_newFace,supp_iff]
    intro u hu
    obtain ⟨h1,h2,_⟩ := extraImage_support hS ha hz (newFace_mem.mp hs) hu
    exact ⟨h1,h2⟩

theorem boundaryMap_chain {σ : Finset α} {a : α} {z : Ch α}
    (ha : a ∈ σ) (hz : bd F z = 0) (htop : cut σ σ z = e ∅)
    (s : Finset (α ⊕ₗ Unit)) (hs : s ∈ boundaryFaces σ) :
    bd F (boundaryMap σ a z (e s)) = boundaryMap σ a z (bd F (e s)) := by
  rcases face_cases s with h | h
  · generalize hT : oldPart s = T at h
    subst s
    rw [boundaryMap_old,bd_e_oldFace,bd_e,map_sum]
    simp_rw [boundaryMap_old]
  · generalize hT : oldPart s = T at h
    subst s
    rw [boundaryMap_new,extraImage_bd ha hz htop (newFace_mem.mp hs),bd_e_newFace,map_add,map_sum]
    simp_rw [boundaryMap_old,boundaryMap_new]

theorem oldParts_disjoint {s t : Finset (α ⊕ₗ Unit)} (h : Disjoint s t) :
    Disjoint (oldPart s) (oldPart t) := by
  rw [disjoint_left]
  intro v hs ht
  exact disjoint_left.mp h (by simpa [oldPart] using hs) (by simpa [oldPart] using ht)

theorem boundaryMap_separated {σ : Finset α} {a : α} {z : Ch α} {S : Set (Finset α)}
    (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (ha : a ∈ σ)
    (hz : supp F S σ.card z)
    {s t : Finset (α ⊕ₗ Unit)} (hs : s ∈ boundaryFaces σ) (ht : t ∈ boundaryFaces σ)
    (hd : Disjoint s t) {u v : Finset α}
    (hu : boundaryMap σ a z (e s) u ≠ 0) (hv : boundaryMap σ a z (e t) v ≠ 0) :
    Disjoint u v := by
  have hdisj := oldParts_disjoint hd
  rcases face_cases s with hs' | hs' <;> rcases face_cases t with ht' | ht'
  · generalize hR : oldPart s = R at hs' hdisj
    generalize hT : oldPart t = T at ht' hdisj
    subst s; subst t
    rw [boundaryMap_old] at hu hv
    have heu : u = R := by by_contra hn; exact hu (by simp [e,Ne.symm hn])
    have hev : v = T := by by_contra hn; exact hv (by simp [e,Ne.symm hn])
    simpa [heu,hev] using hdisj
  · generalize hR : oldPart s = R at hs' hdisj
    generalize hT : oldPart t = T at ht' hdisj
    subst s; subst t
    rw [boundaryMap_old] at hu
    rw [boundaryMap_new] at hv
    have heu : u = R := by by_contra hn; exact hu (by simp [e,Ne.symm hn])
    subst u
    have hR : R ⊆ σ := oldFace_mem.mp hs
    have hV := (extraImage_support hS ha hz (newFace_mem.mp ht) hv).2.2
    rw [disjoint_left]
    intro x hxR hxv
    exact disjoint_left.mp hdisj hxR (hV (mem_inter.mpr ⟨hxv,hR hxR⟩))
  · generalize hR : oldPart s = R at hs' hdisj
    generalize hT : oldPart t = T at ht' hdisj
    subst s; subst t
    rw [boundaryMap_new] at hu
    rw [boundaryMap_old] at hv
    have hev : v = T := by by_contra hn; exact hv (by simp [e,Ne.symm hn])
    subst v
    have hT : T ⊆ σ := oldFace_mem.mp ht
    have hU := (extraImage_support hS ha hz (newFace_mem.mp hs) hu).2.2
    rw [disjoint_left]
    intro x hxu hxT
    exact disjoint_left.mp hdisj (hU (mem_inter.mpr ⟨hxu,hT hxT⟩)) hxT
  · generalize hR : oldPart s = R at hs'
    generalize hT : oldPart t = T at ht'
    subst s; subst t
    exact (disjoint_left.mp hd (newV_mem_newFace R) (newV_mem_newFace T)).elim

/-- A nonzero cycle supported in a single degree gives a homological minor of the boundary of a
simplex on one more vertex. -/
theorem nonzero_cycle_boundary_minor {S : Set (Finset α)}
    (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S)
    {n : ℕ} (hn : 0 < n) {z : Ch α} (hz : supp F S n z) (hb : bd F z = 0)
    (hne : z ≠ 0) :
    ∃ σ : Finset α, σ.card = n ∧ HasMinor (boundaryFaces σ) S := by
  classical
  obtain ⟨σ,hσ⟩ : ∃ σ, z σ ≠ 0 := by
    by_contra hh
    push Not at hh
    exact hne (by ext; simpa using hh _)
  obtain ⟨hσS,hcard⟩ := (supp_iff F).mp hz _ hσ
  have hσne : σ.Nonempty := card_pos.mp (by omega)
  obtain ⟨a,ha⟩ := hσne
  have hz' : supp F S σ.card z := by rwa [hcard]
  have htop := cut_top hz hcard hσ
  refine ⟨σ,hcard,⟨{
    map := boundaryMap σ a z
    augmented := ?_
    graded := boundaryMap_graded hS ha hσS hz'
    chain := boundaryMap_chain ha hb htop
    separated := fun s hs t ht hd u v hu hv => boundaryMap_separated hS ha hz' hs ht hd hu hv
  }⟩⟩
  simpa [oldFace] using boundaryMap_old σ a z ∅



/-! ### Relabelling and hereditary vanishing -/

theorem MinorMap.vertex_augmentation {β : Type*} [LinearOrder β]
    {K : Set (Finset β)} {S : Set (Finset α)} (f : MinorMap K S)
    {v : β} (hv : {v} ∈ K) :
    (∑ i : α, f.map (e {v}) {i}) = 1 := by
  have hh := f.chain {v} hv
  rw [bd_e,sum_singleton,erase_singleton,f.augmented] at hh
  have h := congrArg (fun c : Ch α => c ∅) hh
  simpa [bd_coeff,e] using h

omit [Fintype α] in
theorem MinorMap.chain_commutes {β : Type*} [LinearOrder β]
    {K : Set (Finset β)} {S : Set (Finset α)} (f : MinorMap K S)
    {c : Ch β} (hc : ∀ s, c s ≠ 0 → s ∈ K) :
    bd F (f.map c) = f.map (bd F c) := by
  have he : c = ∑ t ∈ c.support, c t • e t := by
    conv_lhs => rw [← Finsupp.sum_single c]
    simp [Finsupp.sum,e,smul_single]
  conv_lhs => rw [he]
  conv_rhs => rw [he]
  simp only [map_sum,map_smul]
  exact sum_congr rfl fun t ht => by rw [f.chain _ (hc _ (mem_support_iff.mp ht))]

/-- A homological minor composed with an order embedding of the vertices of the source. -/
def MinorMap.restrictEmbedding {β γ : Type*} [LinearOrder β] [LinearOrder γ]
    {K : Set (Finset β)} {L : Set (Finset γ)} {S : Set (Finset α)}
    (f : MinorMap L S) (j : β ↪o γ)
    (hj : ∀ s ∈ K, s.map j.toEmbedding ∈ L) : MinorMap K S where
  map := f.map.comp (cmap F j)
  augmented := by
    rw [LinearMap.comp_apply,e,cmap_single,map_empty,← e]
    exact f.augmented
  graded := by
    intro s hs
    rw [LinearMap.comp_apply,e,cmap_single,← e]
    simpa [card_map] using f.graded _ (hj _ hs)
  chain := by
    intro s hs
    simp only [LinearMap.comp_apply]
    rw [← bd_cmap,e,cmap_single,← e]
    exact f.chain _ (hj _ hs)
  separated := by
    intro s hs t ht hd u v hu hv
    rw [LinearMap.comp_apply,e,cmap_single,← e] at hu hv
    exact f.separated _ (hj _ hs) _ (hj _ ht) ((disjoint_map j.toEmbedding).mpr hd) _ _ hu hv

/-- The boundary of the simplex on `Fin m`: the proper subsets. -/
def simplexBoundary (m : ℕ) : Set (Finset (Fin m)) :=
  {s | s ⊂ (univ : Finset (Fin m))}

omit [Fintype α] in
theorem canonical_boundary_minor {σ : Finset α} {n : ℕ} {S : Set (Finset α)}
    (hcard : σ.card = n) (h : HasMinor (boundaryFaces σ) S) :
    HasMinor (simplexBoundary (n+1)) S := by
  rcases h with ⟨f⟩
  have hc : (newFace σ).card = n+1 := by simp [hcard]
  let j := (newFace σ).orderEmbOfFin hc
  have hmap : (univ : Finset (Fin (n+1))).map j.toEmbedding = newFace σ := by
    ext v
    simp only [mem_map,mem_univ,true_and,RelEmbedding.coe_toEmbedding]
    change v ∈ Set.range j ↔ v ∈ newFace σ
    rw [Finset.range_orderEmbOfFin]
    rfl
  refine ⟨f.restrictEmbedding j ?_⟩
  intro s hs
  change s.map j.toEmbedding ⊂ newFace σ
  rw [← hmap,map_ssubset_map]
  exact hs

/-- **Nonzero cycles and boundary minors.** The boundary of the `(d + 1)`-simplex on `Fin (d + 2)`
is a homological minor of every complex with a nonzero `d`-cycle. -/
theorem nonzero_cycle_canonical_boundary_minor {S : Set (Finset α)}
    (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) {d : ℕ} {z : Ch α}
    (hz : supp F S (d+1) z) (hb : bd F z = 0) (hne : z ≠ 0) :
    HasMinor (simplexBoundary (d+2)) S := by
  obtain ⟨σ,hcard,hminor⟩ := nonzero_cycle_boundary_minor hS (by omega) hz hb hne
  exact canonical_boundary_minor hcard hminor

/-- The boundary of any nonempty simplex is a nonzero chain. -/
theorem bd_e_ne_zero {s : Finset α} (h : s.Nonempty) : bd F (e s) ≠ 0 := by
  obtain ⟨a,ha⟩ := h
  have hval : bd F (e s) (s.erase a) = 1 := by
    rw [bd_coeff,Finset.sum_eq_single a]
    · rw [insert_erase ha]
      simp [e]
    · intro v hv hne
      have hh : insert v (s.erase a) ≠ s := by
        intro h
        have he : a ∉ insert v (s.erase a) := by simp [hne.symm]
        exact he (by rw [h]; exact ha)
      simp [e,hh]
    · simp
  intro he
  rw [he,Finsupp.zero_apply] at hval
  exact zero_ne_one hval

/-- A complex without the boundary of the `(d + 1)`-simplex as a homological minor has no faces
with more than `d + 1` vertices. The boundary of a larger face would be a nonzero `d`-cycle. -/
theorem card_bound_of_forbidden {S : Set (Finset α)}
    (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) {d : ℕ}
    (hNo : ¬HasMinor (simplexBoundary (d+2)) S) :
    ∀ s ∈ S, s.card ≤ d+1 := by
  intro s hs
  by_contra hn
  obtain ⟨t,ht,hcard⟩ := exists_subset_card_eq (s := s) (n := d+2) (by omega)
  have hst := hS s hs t ht
  have he : supp F S (d+2) (e t) := by
    rw [supp_iff]
    intro u hu
    have heq : u = t := by by_contra hn; exact hu (by simp [e,Ne.symm hn])
    subst u
    exact ⟨hst,hcard⟩
  have hb := supp_bd F hS he
  apply hNo (nonzero_cycle_canonical_boundary_minor hS hb (bd_bd F _) ?_)
  apply bd_e_ne_zero
  exact card_pos.mp (by omega)

/-- Every subcomplex of a complex without the boundary of the `(d + 1)`-simplex as a homological
minor has no nonzero cycles in the degrees `q ≥ d`. -/
theorem hereditary_cycle_zero_of_forbidden {S Y : Set (Finset α)}
    (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) {d : ℕ}
    (hNo : ¬HasMinor (simplexBoundary (d+2)) S)
    (hYS : Y ⊆ S) {q : ℕ} (hq : d ≤ q) {z : Ch α}
    (hz : supp F Y (q+1) z) (hb : bd F z = 0) : z = 0 := by
  by_cases heq : q = d
  · subst q
    by_contra hne
    exact hNo (nonzero_cycle_canonical_boundary_minor hS (supp_mono F hYS hz) hb hne)
  · ext s
    rw [Finsupp.zero_apply]
    by_contra hne
    have hs := (supp_iff F).mp hz _ hne
    have hh := card_bound_of_forbidden hS hNo _ (hYS hs.1)
    omega

/-- **Hereditary vanishing.** Every subcomplex of a complex without the boundary of the
`(d + 1)`-simplex as a homological minor has zero homology in the degrees `q ≥ d`. -/
theorem hereditary_hZero_of_forbidden {S Y : Set (Finset α)}
    (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) {d : ℕ}
    (hNo : ¬HasMinor (simplexBoundary (d+2)) S) (hYS : Y ⊆ S)
    {q : ℕ} (hq : d ≤ q) : HZero F Y q := by
  intro z hz hb
  exact ⟨0,supp_zero F _ _,by rw [map_zero,hereditary_cycle_zero_of_forbidden hS hNo hYS hq hz hb]⟩

/-- The vanishing of the singular homology of the realization of a subcomplex in the positive
degrees `k + 1 ≥ d`. -/
theorem singular_homology_zero_of_forbidden {γ : Type} [LinearOrder γ] [Fintype γ]
    (X Y : AbstractSimplicialComplex γ)
    (hYX : cxFaces Y ⊆ cxFaces X) {d k : ℕ} (hk : d ≤ k+1)
    (hNo : ¬HasMinor (simplexBoundary (d+2)) (cxFaces X)) :
    Limits.IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} F) (k+1)).obj
      (ModuleCat.of F F)).obj (TopCat.of Y.Realization)) := by
  rw [isZero_singularHomology_iff_hZero]
  exact hereditary_hZero_of_forbidden (cxFaces_down X) hNo hYX hk



/-- Restrict a homological-minor witness to a subcomplex of its source. -/
def MinorMap.restrictSource {β : Type*} [LinearOrder β]
    {K L : Set (Finset β)} {S : Set (Finset α)} (f : MinorMap L S)
    (hKL : K ⊆ L) : MinorMap K S :=
  ⟨f.map,f.augmented,fun s hs => f.graded s (hKL hs),
    fun s hs => f.chain s (hKL hs),
    fun s hs t ht hd u v hu hv => f.separated s (hKL hs) t (hKL ht) hd u v hu hv⟩

omit [Fintype α] in
/-- A subcomplex of a homological minor is a homological minor. -/
theorem hasMinor_of_subset_source {β : Type*} [LinearOrder β]
    {K L : Set (Finset β)} {S : Set (Finset α)}
    (hKL : K ⊆ L) (h : HasMinor L S) : HasMinor K S := by
  obtain ⟨f⟩ := h
  exact ⟨f.restrictSource hKL⟩

omit [Fintype α] in
theorem MinorMap.map_graded {β : Type*} [LinearOrder β]
    {K : Set (Finset β)} {S : Set (Finset α)} (f : MinorMap K S)
    {n : ℕ} {c : Ch β} (hc : supp F K n c) : supp F S n (f.map c) := by
  have he : c = ∑ t ∈ c.support, c t • e t := by
    conv_lhs => rw [← Finsupp.sum_single c]
    simp [Finsupp.sum,e,smul_single]
  rw [congrArg f.map he,map_sum]
  apply Submodule.sum_mem
  intro t ht
  obtain ⟨htK,htn⟩ := (supp_iff F).mp hc _ (mem_support_iff.mp ht)
  rw [map_smul,← htn]
  exact Submodule.smul_mem _ _ (f.graded _ htK)

omit [Fintype α] in
theorem MinorMap.exists_support_face {β : Type*} [LinearOrder β]
    {K : Set (Finset β)} {S : Set (Finset α)} (f : MinorMap K S)
    {c : Ch β} {u : Finset α} (hu : f.map c u ≠ 0) :
    ∃ s, c s ≠ 0 ∧ f.map (e s) u ≠ 0 := by
  have he : c = ∑ t ∈ c.support, c t • e t := by
    conv_lhs => rw [← Finsupp.sum_single c]
    simp [Finsupp.sum,e,smul_single]
  rw [he,map_sum,Finset.sum_apply'] at hu
  obtain ⟨t,ht,hh⟩ := exists_ne_zero_of_sum_ne_zero hu
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul] at hh
  exact ⟨t,mem_support_iff.mp ht,right_ne_zero_of_mul hh⟩

/-- The composition of two homological minors is a homological minor. -/
def MinorMap.comp {β γ : Type*} [LinearOrder β] [LinearOrder γ]
    {K : Set (Finset β)} {L : Set (Finset γ)} {S : Set (Finset α)}
    (g : MinorMap L S) (f : MinorMap K L) : MinorMap K S where
  map := g.map.comp f.map
  augmented := by rw [LinearMap.comp_apply,f.augmented,g.augmented]
  graded := fun s hs => g.map_graded (f.graded s hs)
  chain := by
    intro s hs
    have h : ∀ t, f.map (e s) t ≠ 0 → t ∈ L := fun t ht =>
      ((supp_iff F).mp (f.graded s hs) t ht).1
    rw [LinearMap.comp_apply,g.chain_commutes h,f.chain s hs,LinearMap.comp_apply]
  separated := by
    intro s hs t ht hd u v hu hv
    obtain ⟨r,hr,hu'⟩ := g.exists_support_face hu
    obtain ⟨r',hr',hv'⟩ := g.exists_support_face hv
    obtain ⟨hR,_⟩ := (supp_iff F).mp (f.graded s hs) _ hr
    obtain ⟨hR',_⟩ := (supp_iff F).mp (f.graded t ht) _ hr'
    exact g.separated _ hR _ hR' (f.separated s hs t ht hd _ _ hr hr') _ _ hu' hv'

/-- **Hereditary vanishing for subcomplexes of the boundary.** If a subcomplex `K` of the boundary
of the `(d + 1)`-simplex is not a homological minor of a complex, then every subcomplex of the
complex has zero homology in the degrees `q ≥ d`. This applies to every complex `K` on `d + 2`
vertices whose faces have at most `d + 1` vertices. -/
theorem hereditary_hZero_of_forbidden_subcomplex {S Y : Set (Finset α)}
    (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) {d : ℕ}
    {K : Set (Finset (Fin (d+2)))} (hK : K ⊆ simplexBoundary (d+2))
    (hNo : ¬HasMinor K S) (hYS : Y ⊆ S) {q : ℕ} (hq : d ≤ q) : HZero F Y q :=
  hereditary_hZero_of_forbidden hS (fun h => hNo (hasMinor_of_subset_source hK h)) hYS hq

/-- A linear projection of the coefficients from an extension field to `ZMod 2` commutes with the
boundary; all signs are `1` in characteristic two. -/
theorem bd_mapRange_coeff {K : Type*} [Field K] [Algebra F K]
    (p : K →ₗ[F] F) (c : Finset α →₀ K) :
    bd F (Finsupp.mapRange p p.map_zero c) =
      Finsupp.mapRange p p.map_zero (bd K c) := by
  have hneg : (-1 : K) = 1 := calc
    (-1 : K) = algebraMap F K (-1) := by rw [map_neg,map_one]
    _ = algebraMap F K 1 := congrArg (algebraMap F K) neg_one_F
    _ = 1 := map_one _
  ext s
  simp only [bd_apply,one_mul,mapRange_apply,sgn,hneg,neg_one_F,one_pow,map_sum]

/-- No nonzero cycles in the degrees `q ≥ d` appear over an extension field: a nonzero coefficient
is detected by a linear projection to `ZMod 2`. -/
theorem hereditary_cycle_zero_over_extension {K : Type*} [Field K] [Algebra F K]
    {S Y : Set (Finset α)} (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) {d : ℕ}
    (hNo : ¬HasMinor (simplexBoundary (d+2)) S)
    (hYS : Y ⊆ S) {q : ℕ} (hq : d ≤ q) {z : Finset α →₀ K}
    (hz : supp K Y (q+1) z) (hb : bd K z = 0) : z = 0 := by
  by_contra hne
  obtain ⟨s,hs⟩ : ∃ s, z s ≠ 0 := by
    by_contra hh
    push Not at hh
    exact hne (by ext; simpa using hh _)
  have hn : z s ∉ (⊥ : Submodule F K) := by simpa using hs
  obtain ⟨p,hp,_⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have hc : supp F Y (q+1) (Finsupp.mapRange p p.map_zero z) := by
    rw [supp_iff]
    intro t ht
    exact (supp_iff K).mp hz _ (fun h => ht (by simp [h]))
  have hbd : bd F (Finsupp.mapRange p p.map_zero z) = 0 := by
    rw [bd_mapRange_coeff,hb]
    ext t
    simp
  have hzero := hereditary_cycle_zero_of_forbidden hS hNo hYS hq hc hbd
  exact hp (by simpa using congrArg (fun c : Ch α => c s) hzero)

/-- Hereditary vanishing over every extension field of `ZMod 2`. -/
theorem hereditary_hZero_over_extension {K : Type*} [Field K] [Algebra F K]
    {S Y : Set (Finset α)} (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) {d : ℕ}
    (hNo : ¬HasMinor (simplexBoundary (d+2)) S) (hYS : Y ⊆ S)
    {q : ℕ} (hq : d ≤ q) : HZero K Y q := by
  intro z hz hb
  exact ⟨0,supp_zero K _ _,by rw [map_zero,hereditary_cycle_zero_over_extension hS hNo
      hYS hq hz hb]⟩

end TopComb.BoundaryMinor
