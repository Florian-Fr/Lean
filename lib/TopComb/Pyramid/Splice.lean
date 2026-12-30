module

public import TopComb.Pyramid.Frames

/-!
# Bases across a connecting morphism

Basis vectors coming from the two sides span the kernel of the
connecting morphism. Lifts of the isolated labels in the preceding
degree complete this basis.
-/

@[expose] public section

noncomputable section

open Module
open scoped Classical

universe u

namespace TopComb.Pyramid

variable {k : Type u} [Field k] {I : Type} {A B C D : I → Prop}
variable {V W X Y Z : Type u} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]

/-- A labelled basis for a subspace, with functionals on the whole space. -/
structure Part (S : Submodule k V) (A : I → Prop) (v : I → V) : Prop where
  mem : ∀ i, A i → v i ∈ S
  span : ∀ T : Submodule k V, (∀ i, A i → v i ∈ T) → S ≤ T
  dual : ∀ i, A i → ∃ f : V →ₗ[k] k, ∀ j, A j → f (v j) = if i = j then 1 else 0

theorem complete (v : I → V) (h : Part (⊤ : Submodule k V) D v) :
    ∃ F : Frame k V D, ∀ i, D i → F.vec i = v i := by
  let w : {i // D i} → V := fun i => v i.val
  have hv (i : {i // D i}) := h.dual i.val i.property
  choose f hf using hv
  have hi : LinearIndependent k w := by
    apply LinearIndependent.of_pairwise_dual_eq_zero_one w f
    · intro i j hij
      rw [show w j = v j.val from rfl,hf i _ j.property,ite_eq_right]
      exact fun h => hij (Subtype.ext h)
    intro i
    rw [show w i = v i.val from rfl,hf i _ i.property,ite_eq_left rfl]
  have hs : ⊤ ≤ Submodule.span k (Set.range w) :=
    h.span _ (fun i hd => Submodule.subset_span ⟨⟨i,hd⟩,rfl⟩)
  refine ⟨⟨Basis.mk hi hs⟩,fun i hd => ?_⟩
  rw [Frame.on _ hd]
  exact Basis.mk_apply hi hs _

/-- Extend a functional through a map, provided it kills the kernel. -/
theorem descend (f : V →ₗ[k] W) (g : V →ₗ[k] k) (h : ∀ x, f x = 0 → g x = 0) :
    ∃ l : W →ₗ[k] k, ∀ x, l (f x) = g x := by
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨l,hl⟩ := LinearMap.exists_extend (g ∘ₗ s)
  refine ⟨l,fun x => ?_⟩
  refine (LinearMap.congr_fun hl (f.rangeRestrict x)).trans ?_
  apply sub_eq_zero.mp
  rw [LinearMap.comp_apply,← map_sub]
  apply h
  rw [map_sub,sub_eq_zero]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict x))

/-- `K` contains the isolated labels of the lower degree. -/
theorem splice {K : I → Prop} (δ : V →ₗ[k] W) (G : Frame k W C)
    (a b : I → V) (ha : Part (LinearMap.ker δ) A a)
    (hk : ∀ i, K i → C i)
    (hs : ∀ x, ∀ i, C i → G.coord i (δ x) ≠ 0 → K i)
    (hb : ∀ i, K i → δ (b i) = G.vec i)
    (hd : ∀ i, A i → ¬ K i) (hu : ∀ i, D i ↔ A i ∨ K i) :
    ∃ F : Frame k V D, (∀ i, A i → F.vec i = a i) ∧ ∀ i, K i → F.vec i = b i := by
  let v (i : I) := if K i then b i else a i
  have va (i) (h : A i) : v i = a i := ite_eq_right (hd i h)
  have vb (i) (h : K i) : v i = b i := ite_eq_left h
  let σ := G.basis.constr k (fun i => b i.val)
  have hσ (i) (h : C i) : σ (G.vec i) = b i := by
    rw [G.on h]
    exact Basis.constr_basis _ _ _ _
  suffices hpart : Part (⊤ : Submodule k V) D v by
    obtain ⟨F,hF⟩ := complete _ hpart
    exact ⟨F,fun i h => (hF i ((hu i).mpr (.inl h))).trans (va i h),
      fun i h => (hF i ((hu i).mpr (.inr h))).trans (vb i h)⟩
  refine ⟨fun _ _ => trivial,?_,?_⟩
  · intro T ht x _
    have ha' : LinearMap.ker δ ≤ T := ha.span T fun i h =>
      va i h ▸ ht i ((hu i).mpr (.inl h))
    have hx : δ x ∈ T.map δ := by
      apply G.supported
      intro i hi h
      have h' := hs x i hi h
      exact ⟨b i,vb i h' ▸ ht i ((hu i).mpr (.inr h')),hb i h'⟩
    obtain ⟨y,hy,he⟩ := hx
    exact (T.sub_mem_iff_left hy).mp (ha' (LinearMap.mem_ker.mpr (by rw [map_sub,he,sub_self])))
  intro i hi
  rcases (hu i).mp hi with h | h
  · obtain ⟨f,hf⟩ := ha.dual i h
    refine ⟨f ∘ₗ (LinearMap.id - σ ∘ₗ δ),fun j hj => ?_⟩
    rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply]
    rcases (hu j).mp hj with g | g
    · rw [va j g,LinearMap.mem_ker.mp (ha.mem j g),map_zero,sub_zero,hf j g]
    rw [vb j g,hb j g,hσ j (hk j g),sub_self,map_zero,ite_eq_right]
    rintro rfl
    exact hd i h g
  refine ⟨G.coord i ∘ₗ δ,fun j hj => ?_⟩
  rw [LinearMap.comp_apply]
  rcases (hu j).mp hj with g | g
  · rw [va j g,LinearMap.mem_ker.mp (ha.mem j g),map_zero,ite_eq_right]
    rintro rfl
    exact hd i g h
  rw [vb j g,hb j g,G.delta]
  simp [hk i h]

end TopComb.Pyramid
