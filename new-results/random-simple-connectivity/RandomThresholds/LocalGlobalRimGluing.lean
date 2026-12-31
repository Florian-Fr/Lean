import RandomThresholds.LocalGlobalDiskHull

/-! Weak image boundary words and exact private-rim gluing. The two
complexes have disjoint vertex types; an explicit annulus of two actual
triangles per boundary position joins their injective domain rims.
Consecutive target labels may coincide. This file proves the actual
simplicial map, nonduplicated triangles and additive area. The
homeomorphism of the glued realization is a separate geometric step. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb

/-- Drawn boundary words permit a constant image step, as can occur on
boundaries of regions in a drawn disk. -/
structure WeakDrawnCircle {ι : Type*} (K : AbstractSimplicialComplex ι) (b : ℕ) where
  vertex : Fin (b+3) → ι
  edge : ∀ i, K.IsEdge (vertex i) (vertex (i+1))

structure WeakDrawnDisk {ι : Type*} {K : AbstractSimplicialComplex ι} {b : ℕ}
    (γ : WeakDrawnCircle K b) where
  domain : DiskDomain b
  vertexMap : Fin domain.n → ι
  simplicial : IsSimplicialVertexMap domain.complex K vertexMap
  boundary_agrees : ∀ i, vertexMap (domain.boundaryVertex i) = γ.vertex i

def DrawnCircle.toWeak {ι : Type*} {K : AbstractSimplicialComplex ι} {b : ℕ}
    (γ : DrawnCircle K b) : WeakDrawnCircle K b := ⟨γ.vertex,γ.edge⟩

def DrawnDisk.toWeak {ι : Type*} {K : AbstractSimplicialComplex ι} {b : ℕ}
    {γ : DrawnCircle K b} (d : DrawnDisk γ) : WeakDrawnDisk γ.toWeak :=
  ⟨d.domain,d.vertexMap,d.simplicial,d.boundary_agrees⟩

namespace WeakDrawnCircle
variable {ι : Type*} {K : AbstractSimplicialComplex ι} {b : ℕ} (γ : WeakDrawnCircle K b)

def fillingAreas : Set ℕ := {n | ∃ d : WeakDrawnDisk γ, d.domain.area = n}
noncomputable def minimumArea : ℕ := sInf γ.fillingAreas

theorem minimum_le (d : WeakDrawnDisk γ) : γ.minimumArea ≤ d.domain.area := Nat.sInf_le ⟨d,rfl⟩

theorem exists_minimum (hd : Nonempty (WeakDrawnDisk γ)) : ∃ d : WeakDrawnDisk γ,
    d.domain.area = γ.minimumArea := by
  obtain ⟨d⟩ := hd
  have h : γ.fillingAreas.Nonempty := ⟨d.domain.area,d,rfl⟩
  exact Nat.sInf_mem h

end WeakDrawnCircle

/-- Input for the actual private annular gluing. Domain rims are
injectively indexed; their common image word is entirely arbitrary. -/
structure RimGluing {α β ι : Type*} (A : AbstractSimplicialComplex α)
    (B : AbstractSimplicialComplex β) (K : AbstractSimplicialComplex ι) (b : ℕ) where
  leftRim : Fin (b+3) → α
  rightRim : Fin (b+3) → β
  left_inj : Function.Injective leftRim
  right_inj : Function.Injective rightRim
  left_edge : ∀ i, A.IsEdge (leftRim i) (leftRim (i+1))
  right_edge : ∀ i, B.IsEdge (rightRim i) (rightRim (i+1))
  leftMap : α → ι
  rightMap : β → ι
  left_simplicial : IsSimplicialVertexMap A K leftMap
  right_simplicial : IsSimplicialVertexMap B K rightMap
  agreement : ∀ i, leftMap (leftRim i) = rightMap (rightRim i)

namespace RimGluing
variable {α β ι : Type*} [DecidableEq α] [DecidableEq β]
variable {A : AbstractSimplicialComplex α} {B : AbstractSimplicialComplex β}
variable {K : AbstractSimplicialComplex ι} {b : ℕ} (G : RimGluing A B K b)

private theorem pos_ne_next (i : Fin (b+3)) : i ≠ i+1 := by
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.val_add_one] at hv
  by_cases hlast : i = Fin.last (b+2)
  · simp [hlast,Fin.val_last] at hv
  · simp [hlast] at hv

/-- Two actual annular triangles per boundary position. -/
def rimTriangle (r : Bool × Fin (b+3)) : Finset (α ⊕ β) :=
  if r.1 then {Sum.inl (G.leftRim r.2),Sum.inl (G.leftRim (r.2+1)),Sum.inr (G.rightRim (r.2+1))}
  else {Sum.inl (G.leftRim r.2),Sum.inr (G.rightRim r.2),Sum.inr (G.rightRim (r.2+1))}

theorem rimTriangle_card (r : Bool × Fin (b+3)) : (G.rimTriangle r).card = 3 := by
  rcases r with ⟨k,i⟩
  have hl : G.leftRim i ≠ G.leftRim (i+1) := fun h => pos_ne_next i (G.left_inj h)
  have hr : G.rightRim i ≠ G.rightRim (i+1) := fun h => pos_ne_next i (G.right_inj h)
  cases k <;> simp [rimTriangle,hl,hr]

/-- The two old complexes use disjoint private labels. -/
def glueGenerator (s : Finset (α ⊕ β)) : Prop :=
  (∃ t ∈ A, s = t.image Sum.inl) ∨ (∃ t ∈ B, s = t.image Sum.inr) ∨ ∃ r, s = G.rimTriangle r

def gluedComplex : AbstractSimplicialComplex (α ⊕ β) :=
  TauCeti.AbstractSimplicialComplex.ofGenerators {s | G.glueGenerator s} (by
    intro v
    cases v with
    | inl a => exact ⟨{Sum.inl a},Or.inl ⟨{a},A.singleton_mem a,by simp⟩,mem_singleton_self _⟩
    | inr b => exact ⟨{Sum.inr b},Or.inr (Or.inl ⟨{b},B.singleton_mem b,by simp⟩),mem_singleton_self _⟩)

theorem rimTriangle_mem (r : Bool × Fin (b+3)) : G.rimTriangle r ∈ G.gluedComplex := by
  apply TauCeti.AbstractSimplicialComplex.mem_ofGenerators_of_mem
  · exact Or.inr (Or.inr ⟨r,rfl⟩)
  · exact card_pos.mp (by rw [G.rimTriangle_card]; decide)

def gluedMap : α ⊕ β → ι := Sum.elim G.leftMap G.rightMap

/-- The actual gluing map is simplicial, including the private annulus.
Each annular triangle maps into one old boundary edge (possibly a vertex). -/
theorem gluedMap_simplicial : IsSimplicialVertexMap G.gluedComplex K G.gluedMap := by
  intro s hs
  obtain ⟨_,t,ht,hst⟩ := TauCeti.AbstractSimplicialComplex.mem_ofGenerators.mp hs
  rcases ht with ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩ | ⟨⟨k,i⟩,rfl⟩
  · obtain ⟨τ,hτ,hm⟩ := G.left_simplicial u hu
    refine ⟨τ,hτ,?_⟩
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (hst hx)
    exact hm a ha
  · obtain ⟨τ,hτ,hm⟩ := G.right_simplicial u hu
    refine ⟨τ,hτ,?_⟩
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (hst hx)
    exact hm a ha
  · obtain ⟨τ,hτ,hu,hv⟩ := A.isEdge_iff.mp (G.left_edge i)
    obtain ⟨ρ,hρ,hm⟩ := G.left_simplicial τ hτ
    have h₁ := hm _ hu
    have h₂ := hm _ hv
    refine ⟨ρ,hρ,?_⟩
    intro x hx
    have hx' := hst hx
    cases k
    · simp only [rimTriangle,Bool.false_eq_true,ite_false,mem_insert,mem_singleton] at hx'
      rcases hx' with rfl | rfl | rfl
      · exact h₁
      · change G.rightMap (G.rightRim i) ∈ ρ
        exact G.agreement i ▸ h₁
      · change G.rightMap (G.rightRim (i+1)) ∈ ρ
        exact G.agreement (i+1) ▸ h₂
    · simp only [rimTriangle,ite_true,mem_insert,mem_singleton] at hx'
      rcases hx' with rfl | rfl | rfl
      · exact h₁
      · exact h₂
      · change G.rightMap (G.rightRim (i+1)) ∈ ρ
        exact G.agreement (i+1) ▸ h₂

variable [Fintype α] [Fintype β]

/-- Finite projections of a face onto the two private vertex types. -/
def leftPart (s : Finset (α ⊕ β)) : Finset α := univ.filter fun a => Sum.inl a ∈ s
def rightPart (s : Finset (α ⊕ β)) : Finset β := univ.filter fun b => Sum.inr b ∈ s

omit [Fintype β] in
theorem leftPart_false (i : Fin (b+3)) : leftPart (G.rimTriangle (false,i)) = {G.leftRim i} := by
  ext a; simp [leftPart,rimTriangle]

omit [Fintype β] in
theorem leftPart_true (i : Fin (b+3)) : leftPart (G.rimTriangle (true,i)) = {G.leftRim i,G.leftRim (i+1)} := by
  ext a; simp [leftPart,rimTriangle]

omit [Fintype α] in
theorem rightPart_false (i : Fin (b+3)) : rightPart (G.rimTriangle (false,i)) = {G.rightRim i,G.rightRim (i+1)} := by
  ext a; simp [rightPart,rimTriangle]

omit [Fintype α] in
theorem rightPart_true (i : Fin (b+3)) : rightPart (G.rimTriangle (true,i)) = {G.rightRim (i+1)} := by
  ext a; simp [rightPart,rimTriangle]

/-- All annular triangles are distinct actual simplices. -/
theorem rimTriangle_injective : Function.Injective G.rimTriangle := by
  rintro ⟨k,i⟩ ⟨l,j⟩ h
  have hL := congrArg leftPart h
  have hR := congrArg rightPart h
  have hl (i : Fin (b+3)) : ({G.leftRim i,G.leftRim (i+1)}:Finset α).card = 2 :=
    card_pair (fun h => pos_ne_next i (G.left_inj h))
  cases k <;> cases l
  · simp only [leftPart_false,singleton_inj] at hL
    exact congrArg (Prod.mk false) (G.left_inj hL)
  · rw [G.leftPart_false,G.leftPart_true] at hL
    have := congrArg Finset.card hL
    rw [card_singleton,hl] at this
    contradiction
  · rw [G.leftPart_true,G.leftPart_false] at hL
    have := congrArg Finset.card hL
    rw [hl,card_singleton] at this
    contradiction
  · simp only [rightPart_true,singleton_inj] at hR
    exact congrArg (Prod.mk true) (add_right_cancel (G.right_inj hR))

theorem rimTriangle_count : (univ.image G.rimTriangle).card = 2*(b+3) := by
  rw [card_image_of_injective _ G.rimTriangle_injective,card_univ,Fintype.card_prod]
  simp

/-- Finite actual face families on an arbitrary finite vertex type. -/
noncomputable def finiteFaces {V : Type*} [Fintype V] [DecidableEq V]
    (L : AbstractSimplicialComplex V) (n : ℕ) : Finset (Finset V) := by
  classical exact univ.filter fun s => s ∈ L ∧ s.card = n

@[simp] theorem mem_finiteFaces {V : Type*} [Fintype V] [DecidableEq V]
    (L : AbstractSimplicialComplex V) (n : ℕ) (s : Finset V) : s ∈ finiteFaces L n ↔ s ∈ L ∧ s.card = n := by
  classical simp [finiteFaces]

/-- When the original complexes have dimension at most two, the actual
triangles of the glued complex are precisely the disjoint old triangle
families and the new annular triangles. -/
theorem glued_triangles (hA : ∀ t ∈ A, t.card ≤ 3) (hB : ∀ t ∈ B, t.card ≤ 3) :
    finiteFaces G.gluedComplex 3 = (finiteFaces A 3).image (fun s => s.image Sum.inl) ∪
      (finiteFaces B 3).image (fun s => s.image Sum.inr) ∪ univ.image G.rimTriangle := by
  classical
  ext s
  rw [mem_finiteFaces]
  constructor
  · rintro ⟨hs,hcard⟩
    obtain ⟨_,t,ht,hst⟩ := TauCeti.AbstractSimplicialComplex.mem_ofGenerators.mp hs
    rcases ht with ⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩ | ⟨r,rfl⟩
    · have hle := hA t ht
      have hcard' : (t.image (Sum.inl : α → α ⊕ β)).card = t.card := card_image_of_injective _ Sum.inl_injective
      have hle' := card_le_card hst
      have heq := eq_of_subset_of_card_le hst (by omega)
      exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨t,(mem_finiteFaces _ _ _).mpr ⟨ht,by omega⟩,heq.symm⟩))
    · have hle := hB t ht
      have hcard' : (t.image (Sum.inr : β → α ⊕ β)).card = t.card := card_image_of_injective _ Sum.inr_injective
      have hle' := card_le_card hst
      have heq := eq_of_subset_of_card_le hst (by omega)
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨t,(mem_finiteFaces _ _ _).mpr ⟨ht,by omega⟩,heq.symm⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨r,mem_univ _,(eq_of_subset_of_card_le hst (by rw [G.rimTriangle_card,hcard])).symm⟩)
  · intro h
    rcases mem_union.mp h with h | h
    · rcases mem_union.mp h with h | h
      · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
        obtain ⟨ht,hcard⟩ := (mem_finiteFaces _ _ _).mp ht
        refine ⟨TauCeti.AbstractSimplicialComplex.mem_ofGenerators_of_mem (Or.inl ⟨t,ht,rfl⟩)
          ((A.isRelLowerSet_faces ht).1.image _),?_⟩
        rw [card_image_of_injective _ Sum.inl_injective,hcard]
      · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
        obtain ⟨ht,hcard⟩ := (mem_finiteFaces _ _ _).mp ht
        refine ⟨TauCeti.AbstractSimplicialComplex.mem_ofGenerators_of_mem (Or.inr (Or.inl ⟨t,ht,rfl⟩))
          ((B.isRelLowerSet_faces ht).1.image _),?_⟩
        rw [card_image_of_injective _ Sum.inr_injective,hcard]
    · obtain ⟨r,_,rfl⟩ := mem_image.mp h
      exact ⟨G.rimTriangle_mem r,G.rimTriangle_card r⟩

/-- Exact triangle count: no outside or replacement triangles are
identified, and the annular collar contributes exactly 2ℓ. -/
theorem glued_triangle_count (hA : ∀ t ∈ A, t.card ≤ 3) (hB : ∀ t ∈ B, t.card ≤ 3) :
    (finiteFaces G.gluedComplex 3).card = (finiteFaces A 3).card + (finiteFaces B 3).card + 2*(b+3) := by
  classical
  let L := (finiteFaces A 3).image (fun s => s.image (Sum.inl : α → α ⊕ β))
  let R := (finiteFaces B 3).image (fun s => s.image (Sum.inr : β → α ⊕ β))
  let N := univ.image G.rimTriangle
  have hLR : Disjoint L R := by
    rw [disjoint_left]
    intro s hs ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
    obtain ⟨b,_,heq⟩ := mem_image.mp ht
    obtain ⟨v,hv⟩ := card_pos.mp (by rw [(mem_finiteFaces _ _ _).mp ha |>.2]; decide)
    have hm : Sum.inl v ∈ a.image (Sum.inl : α → α ⊕ β) := mem_image_of_mem _ hv
    rw [← heq] at hm
    simp at hm
  have hNL : Disjoint L N := by
    rw [disjoint_left]
    intro s hs ht
    obtain ⟨a,_,rfl⟩ := mem_image.mp hs
    obtain ⟨⟨k,i⟩,_,heq⟩ := mem_image.mp ht
    have hm : Sum.inr (G.rightRim (i+1)) ∈ G.rimTriangle (k,i) := by cases k <;> simp [rimTriangle]
    rw [heq] at hm
    simp at hm
  have hNR : Disjoint R N := by
    rw [disjoint_left]
    intro s hs ht
    obtain ⟨a,_,rfl⟩ := mem_image.mp hs
    obtain ⟨⟨k,i⟩,_,heq⟩ := mem_image.mp ht
    have hm : Sum.inl (G.leftRim i) ∈ G.rimTriangle (k,i) := by cases k <;> simp [rimTriangle]
    rw [heq] at hm
    simp at hm
  rw [G.glued_triangles hA hB]
  change (L ∪ R ∪ N).card = _
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hNL,hNR⟩),card_union_of_disjoint hLR,G.rimTriangle_count]
  rw [card_image_of_injective _ (image_injective Sum.inl_injective),card_image_of_injective _ (image_injective Sum.inr_injective)]

end RimGluing
end RandomThresholds.LocalGlobal
