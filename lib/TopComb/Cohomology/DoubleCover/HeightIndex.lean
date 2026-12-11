module

public import TopComb.Cohomology.ModTwo.CupPowers
public import Mathlib.Topology.Covering.Quotient
public import TopComb.Cohomology.ModTwo.Basic
public import TopComb.Index.Basic

@[expose] public section

/-!
# The index of a double cover bounds the height of its classes

If the deck involution has index at most `d`, the base is covered by `d + 1` open sets over which
the cover has sections, so every degree-one mod-2 class killed by the projection has vanishing `(d +
1)`-st power (`Height.DoubleCover.power_zero_of_index`).

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/CoverHeightIndex.lean`.
-/

noncomputable section
namespace TopComb.Height.DoubleCover

open Set Topology CategoryTheory
variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [MulAction ℤˣ E]
variable {p : C(E,B)} (hp : IsQuotientCoveringMap p ℤˣ)

include hp in
/-- On the positive half of a real odd coordinate the projection is an open embedding. -/
theorem positive_embedding (u : C(E,ℝ)) (hu : ∀ x, u ((-1 : ℤˣ) • x) = -u x) :
    IsOpenEmbedding (fun x : {e : E // 0 < u e} => p x.val) := by
  apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
  refine ⟨p.continuous.comp continuous_subtype_val, ?_,
    hp.isCoveringMap.isOpenMap.domRestrict (isOpen_lt continuous_const u.continuous)⟩
  intro a b h
  obtain ⟨g,hg⟩ := hp.apply_eq_iff_mem_orbit.mp h
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact Subtype.ext ((one_smul _ b.val).symm.trans hg).symm
  · have he := congrArg u hg
    rw [hu] at he
    linarith [a.property,b.property]

include hp in
/-- The nonzero coordinate sets of an odd map give an open cover of the orbit space.
Choosing the positive sheet gives a continuous section on each member. -/
theorem sections_of_index {d : ℕ} (h : IndexLE (fun e : E => (-1 : ℤˣ) • e) d) :
    ∃ U : Fin (d+1) → TopologicalSpace.Opens B, (∀ b, ∃ i, b ∈ U i) ∧
      ∀ i, ∃ s : C(↥(U i),E), ∀ b, p (s b) = b.val := by
  obtain ⟨u,hu,ho⟩ := h
  let v (i : Fin (d+1)) : C(E,ℝ) :=
    ⟨fun e => u e i,(PiLp.continuous_apply 2 _ i).comp u.continuous⟩
  have hv (i : Fin (d+1)) (e : E) : v i ((-1 : ℤˣ) • e) = -(v i e) :=
    congrArg (fun z : EuclideanSpace ℝ (Fin (d+1)) => z i) (ho e)
  let A (i : Fin (d+1)) := {e : E // 0 < v i e}
  let q (i : Fin (d+1)) (x : A i) := p x.val
  have he (i : Fin (d+1)) : IsOpenEmbedding (q i) := positive_embedding hp (v i) (hv i)
  let U (i : Fin (d+1)) : TopologicalSpace.Opens B := ⟨range (q i),(he i).isOpen_range⟩
  refine ⟨U, ?_, fun i => ?_⟩
  · intro b
    obtain ⟨e,rfl⟩ := hp.surjective b
    have hn : ∃ i, v i e ≠ 0 := by
      by_contra! hz
      have zero : u e = 0 := by ext i; exact hz i
      simpa [zero] using hu e
    obtain ⟨i,hi⟩ := hn
    refine ⟨i,?_⟩
    rcases lt_or_gt_of_ne hi with hneg | hpos
    · exact ⟨⟨(-1 : ℤˣ) • e,by rw [hv]; linarith⟩,hp.map_smul _⟩
    · exact ⟨⟨e,hpos⟩,rfl⟩
  · let e := (he i).toIsEmbedding.toHomeomorph
    refine ⟨⟨fun x => (e.symm x).val, continuous_subtype_val.comp e.symm.continuous⟩,fun x => ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply x)

omit [MulAction ℤˣ E] in
/-- Any degree-one mod-two class killed by the projection vanishes over a section. -/
theorem restrict_zero_of_section (U : Set B) (s : C(U,E)) (hs : ∀ b, p (s b) = b.val)
    (w : H B 1) (hz : TopCat.singularCohomologyMap (TopCat.ofHom p) 1 w = 0) : res U w = 0 := by
  have eq : inc U = TopCat.ofHom s ≫ TopCat.ofHom p :=
    ConcreteCategory.hom_ext _ _ fun b => (hs b).symm
  rw [res, eq, TopCat.singularCohomologyMap_comp, ModuleCat.comp_apply,hz,map_zero]

include hp in
/-- The mapping index bounds the cup-height of every mod-two class of degree one
which pulls back to zero on the double cover. -/
theorem power_zero_of_index (w : H B 1) (hz : TopCat.singularCohomologyMap (TopCat.ofHom p) 1 w = 0)
    {d n : ℕ} (h : IndexLE (fun e : E => (-1 : ℤˣ) • e) d) (hn : d < n+1) :
    power w n = 0 := by
  obtain ⟨U,hU,hs⟩ := sections_of_index hp h
  apply persist w (n := d) _ (by omega)
  apply power_zero w d U hU
  intro i
  obtain ⟨s,he⟩ := hs i
  exact restrict_zero_of_section _ s he w hz

end TopComb.Height.DoubleCover
