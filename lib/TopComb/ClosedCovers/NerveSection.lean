module

public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import TopComb.ClosedCovers.LevelSets
public import TopComb.ClosedCovers.Thickening
public import TopComb.Simplicial.StraightLine

/-!
# The map from the nerve of a closed cover to the space

Let `A i` be finitely many nonempty closed subsets of a space `X` such that every nonempty
intersection of them is contractible. No homotopy extension property is assumed.

* `TopComb.ClosedCovers.HasNeighborhoodExtension Z Y`: every continuous map from a closed subset of
  `Z` to `Y` extends continuously to an open neighborhood of the subset.
* `TopComb.ClosedCovers.exists_nerveSection`: there is a map `G` from the realization of the nerve
  to `X` that sends a point whose `i`-th coordinate is the largest one into `A i`. If `b : S → X` is
  a map from a normal space such that maps from closed subsets of `S × [0, 1]^m` to `X` extend to
  neighborhoods, then `b` is homotopic to `G ∘ f` for every map `f` from `S` to the nerve that is
  subordinate to certain open sets `U i ⊇ b⁻¹(A i)`.
* `TopComb.ClosedCovers.homotopic_id_of_mapsTo`: if a map `f` from `X` to the nerve is subordinate
  to open sets `U i ⊇ A i` with the same nerve, then `f ∘ G` is homotopic to the identity.

For the second statement the successive contractions of `TopComb.ClosedCovers.ChainContraction`
define a map on a closed subset of `S × [0, 1]^m` that contains `(s, 0)` and `(s, w)`, where `w` are
the weights that belong to a point of the nerve. It extends to a neighborhood of this subset, and by
the tube lemma the neighborhood contains the segment from `(s, 0)` to `(s, w)` also if `s` is only
close to the sets `b⁻¹(A i)` that belong to `w`.
-/

public section

open Set Topology unitInterval AbstractSimplicialComplex
open scoped NNReal

universe u v w

namespace TopComb.ClosedCovers

/-- **Extension to neighborhoods.** Every continuous map from a closed subset of `Z` to `Y` extends
continuously to an open neighborhood of the subset. If this holds for all metrizable spaces `Z` and
`Y` is metrizable, then `Y` is an absolute neighborhood retract. -/
@[expose] def HasNeighborhoodExtension (Z Y : Type*) [TopologicalSpace Z] [TopologicalSpace Y] :
    Prop :=
  ∀ D : Set Z, IsClosed D → ∀ f : C(D, Y), ∃ (O : Set Z) (_ : IsOpen O) (h : D ⊆ O) (F : C(O, Y)),
    ∀ d : D, F (inclusion h d) = f d

variable {X : Type u} [TopologicalSpace X] {ι : Type v}

/-- The support of a system of weights. -/
private noncomputable def supp [Finite ι] (s : Finset ι → I) : Finset (Finset ι) :=
  (toFinite {J | s J ≠ 0}).toFinset

private theorem mem_supp [Finite ι] {s : Finset ι → I} {J : Finset ι} : J ∈ supp s ↔ s J ≠ 0 := by
  simp [supp]

/-- The weights with support in `c` such that some weight is `1`. -/
private def topWeights (c : Finset (Finset ι)) : Set (Finset ι → I) :=
  {s | (∀ J ∉ c, s J = 0) ∧ ∃ J, s J = 1}

private theorem isClosed_support (c : Finset (Finset ι)) :
    IsClosed {s : Finset ι → I | ∀ J ∉ c, s J = 0} := by
  simp only [ofPred_forall]
  exact isClosed_iInter fun J => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply J) continuous_const

private theorem isClosed_topWeights [Finite ι] (c : Finset (Finset ι)) :
    IsClosed (topWeights c) := by
  have := Fintype.ofFinite ι
  refine (isClosed_support c).inter (?_ : IsClosed {s : Finset ι → I | ∃ J, s J = 1})
  simp only [ofPred_exists]
  exact isClosed_iUnion_of_finite fun J => isClosed_eq (continuous_apply J) continuous_const

omit [TopologicalSpace X] in
/-- A nonempty chain of nonempty faces of the nerve: the corresponding intersections have a common
point. -/
private theorem exists_common_point {A : ι → Set X} {c : Finset (Finset ι)} (hc : IsNonemptyChain c)
    (hcA : ∀ J ∈ c, (⋂ i ∈ J, A i).Nonempty) (hne : c.Nonempty) :
    ∃ x, ∀ J ∈ c, x ∈ ⋂ i ∈ J, A i := by
  obtain ⟨J, hJ, hmax⟩ := c.exists_max_image Finset.card hne
  obtain ⟨x, hx⟩ := hcA J hJ
  refine ⟨x, fun J' hJ' => biInter_subset_biInter_left ?_ hx⟩
  rcases hc.2.total hJ hJ' with h | h
  · exact (Finset.eq_of_subset_of_card_le h (hmax J' hJ')).ge
  · exact h

variable [Finite ι]

/-- The map from the nerve and the neighborhood extension of the contractions. -/
theorem exists_nerveSection {A : ι → Set X} (hA : ∀ i, (A i).Nonempty)
    (hcl : ∀ i, IsClosed (A i))
    (hcontr : ∀ J : Finset ι, J.Nonempty → (⋂ i ∈ J, A i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ J, A i)) :
    ∃ G : C((nerve A hA).Realization, X), (∀ t i, (∀ k, t.1 k ≤ t.1 i) → G t ∈ A i) ∧
      ∀ {S : Type w} [TopologicalSpace S] [NormalSpace S],
        HasNeighborhoodExtension (S × (Finset ι → I)) X → ∀ b : C(S, X),
          ∃ U : ι → Set S, (∀ i, IsOpen (U i)) ∧ (∀ i, b ⁻¹' A i ⊆ U i) ∧
            ∀ f : C(S, (nerve A hA).Realization), (∀ s i, (f s).1 i ≠ 0 → s ∈ U i) →
              b.Homotopic (G.comp f) := by
  classical
  have := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty X with hX | hX
  · have hK : IsEmpty (nerve A hA).Realization := ⟨fun t => by
      obtain ⟨j, -⟩ := ((nerve A hA).isRelLowerSet_faces ((nerve A hA).support_mem t)).1
      exact hX.elim (hA j).some⟩
    refine ⟨⟨fun t => hK.elim t, continuous_of_const fun t => hK.elim t⟩, fun t => hK.elim t, ?_⟩
    intro S _ _ _ b
    have hS : IsEmpty S := ⟨fun s => hX.elim (b s)⟩
    refine ⟨fun _ => univ, fun _ => isOpen_univ, fun _ => subset_univ _, fun f _ => ?_⟩
    rw [show b = ContinuousMap.comp _ f from ContinuousMap.ext fun s => hS.elim s]
  obtain ⟨F, F0, Fc, F1, FA⟩ := exists_chainContraction hcontr
  obtain ⟨a, hac, ha⟩ := exists_levelWeights (ι := ι)
  let K := nerve A hA
  -- the weights of a point of the nerve
  let q : K.Realization → ι → ℝ≥0 := fun t i => ⟨t.1 i, Realization.nonneg K t i⟩
  have hq0 : ∀ t, q t ≠ 0 := fun t h => by
    obtain ⟨j, hj⟩ := (K.isRelLowerSet_faces (K.support_mem t)).1
    exact Finsupp.mem_support_iff.1 hj (congrArg NNReal.toReal (congrFun h j))
  have hqc : Continuous q := continuous_pi fun i =>
    ((continuous_apply i).comp (continuous_realization_coe K)).subtype_mk _
  let wt : K.Realization → Finset ι → I := fun t => a (q t)
  have hwc : Continuous wt := hac.comp_continuous hqc hq0
  have hwJ : ∀ t J, wt t J ≠ 0 → J ⊆ t.1.support := fun t J hJ i hi =>
    Finsupp.mem_support_iff.2 fun h => (ha _ (hq0 t)).2.2.1 J hJ i hi (Subtype.ext h)
  have hwK : ∀ t J, wt t J ≠ 0 → (⋂ i ∈ J, A i).Nonempty := fun t J hJ =>
    ((K.isRelLowerSet_faces (K.support_mem t)).2 (hwJ t J hJ) ((ha _ (hq0 t)).1 J hJ)).2
  have hwch : ∀ t, IsNonemptyChain (supp (wt t)) := fun t =>
    ⟨fun J hJ => (ha _ (hq0 t)).1 J (mem_supp.1 hJ), fun J hJ J' hJ' _ =>
      (ha _ (hq0 t)).2.1 J J' (mem_supp.1 hJ) (mem_supp.1 hJ')⟩
  have hw1 : ∀ t, ∃ J, wt t J = 1 := fun t => (ha _ (hq0 t)).2.2.2.1
  have hwtop : ∀ t, wt t ∈ topWeights (supp (wt t)) := fun t =>
    ⟨fun J hJ => not_not.1 fun h => hJ (mem_supp.2 h), hw1 t⟩
  -- the value of the contraction at a weight system with some weight `1`
  have hdom : ∀ {x : X} {s : Finset ι → I} {c}, (x, s) ∈ chainDomain A c →
      (x, s) ∈ chainDomain A (supp s) ∧ supp s ⊆ c := fun {x s c} h => by
    have hsub : supp s ⊆ c := fun J hJ => not_not.1 fun hJc => mem_supp.1 hJ (h.1 J hJc)
    exact ⟨⟨fun J hJ => not_not.1 fun h => hJ (mem_supp.2 h), fun J hJ => h.2 J (hsub hJ)⟩, hsub⟩
  have hch : ∀ {c c' : Finset (Finset ι)}, IsNonemptyChain c → c' ⊆ c → IsNonemptyChain c' :=
    fun hc h => ⟨fun J hJ => hc.1 J (h hJ), hc.2.mono (Finset.coe_subset.2 h)⟩
  let g : (Finset ι → I) → X := fun s =>
    F (Classical.epsilon fun x => (x, s) ∈ chainDomain A (supp s)) s
  have hgF : ∀ {x s c}, IsNonemptyChain c → (x, s) ∈ chainDomain A c → (∃ J, s J = 1) →
      F x s = g s := fun {x s c} hc h h1 =>
    F1 _ (hch hc (hdom h).2) _ _ s (hdom h).1
      (Classical.epsilon_spec (p := fun x => (x, s) ∈ chainDomain A (supp s)) ⟨x, (hdom h).1⟩) h1
  let C := {c : Finset (Finset ι) // IsNonemptyChain c ∧ ∀ J ∈ c, (⋂ i ∈ J, A i).Nonempty}
  have hgcont : ∀ c : C, ContinuousOn g (topWeights c.1) := fun c => by
    by_cases hne : c.1.Nonempty
    · obtain ⟨x, hx⟩ := exists_common_point c.2.1 c.2.2 hne
      have h1 : ContinuousOn (fun s : Finset ι → I => F x s) (topWeights c.1) :=
        (Fc c.1 c.2.1).comp (f := fun s => (x, s)) (by fun_prop) fun s hs => ⟨hs.1, hx⟩
      exact h1.congr fun s hs => (hgF c.2.1 (x := x) ⟨hs.1, hx⟩ hs.2).symm
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have : topWeights c.1 = ∅ := eq_empty_of_forall_notMem fun s ⟨h, J, hJ⟩ => by
        rw [hne] at h
        exact zero_ne_one ((h J (Finset.notMem_empty J)).symm.trans hJ)
      rw [this]
      exact continuousOn_empty _
  have hwC : ∀ t, ∃ c : C, wt t ∈ topWeights c.1 := fun t =>
    ⟨⟨supp (wt t), hwch t, fun J hJ => hwK t J (mem_supp.1 hJ)⟩, hwtop t⟩
  have hgc : ContinuousOn g (⋃ c : C, topWeights c.1) :=
    (locallyFinite_of_finite _).continuousOn_iUnion (fun c => isClosed_topWeights c.1) hgcont
  let G : C(K.Realization, X) := ⟨fun t => g (wt t), hgc.comp_continuous hwc fun t =>
    mem_iUnion.2 (hwC t)⟩
  refine ⟨G, fun t i hi => ?_, ?_⟩
  · have hne : (supp (wt t)).Nonempty := by
      obtain ⟨J, hJ⟩ := hw1 t
      exact ⟨J, mem_supp.2 fun h => zero_ne_one (h.symm.trans hJ)⟩
    obtain ⟨x, hx⟩ := exists_common_point (hwch t) (fun J hJ => hwK t J (mem_supp.1 hJ)) hne
    have hxd : (x, wt t) ∈ chainDomain A (supp (wt t)) := ⟨(hwtop t).1, hx⟩
    change g (wt t) ∈ A i
    rw [← hgF (hwch t) hxd (hw1 t)]
    exact FA _ (hwch t) _ _ hxd i (fun J hJ => (ha _ (hq0 t)).2.2.2.2 i
      (fun k => NNReal.coe_le_coe.1 (hi k)) J (mem_supp.1 hJ)) hne
  intro S _ _ hS b
  -- the map on a closed subset of `S × [0, 1]^m`
  let Ψ : S × (Finset ι → I) → X := fun p => if ∃ J, p.2 J = 1 then g p.2 else F (b p.1) p.2
  let C' := {c : Finset (Finset ι) // IsNonemptyChain c}
  let D₁ : C' → Set (S × (Finset ι → I)) := fun c =>
    (fun p => (b p.1, p.2)) ⁻¹' chainDomain A c.1
  let D₂ : C → Set (S × (Finset ι → I)) := fun c => Prod.snd ⁻¹' topWeights c.1
  let D : C' ⊕ C → Set (S × (Finset ι → I)) := Sum.elim D₁ D₂
  have hDcl : ∀ c, IsClosed (D c) := by
    rintro (c | c)
    · exact (isClosed_chainDomain hcl c.1).preimage (by fun_prop)
    · exact (isClosed_topWeights c.1).preimage continuous_snd
  have hΨ : ContinuousOn Ψ (⋃ c, D c) := by
    refine (locallyFinite_of_finite _).continuousOn_iUnion hDcl ?_
    rintro (c | c)
    · have h1 : ContinuousOn (fun p : S × (Finset ι → I) => F (b p.1) p.2) (D₁ c) :=
        (Fc c.1 c.2).comp (f := fun p : S × (Finset ι → I) => (b p.1, p.2))
          (by fun_prop) fun p hp => hp
      refine h1.congr fun p hp => ?_
      by_cases h : ∃ J, p.2 J = 1
      · simp only [Ψ, h, ite_true]
        exact (hgF c.2 hp h).symm
      · simp only [Ψ, h, ite_false]
    · refine ((hgcont c).comp continuousOn_snd fun p hp => hp).congr fun p hp => ?_
      simp only [Ψ, ite_eq_left hp.2, Function.comp_apply]
  obtain ⟨O, hO, hDO, Θ, hΘ⟩ := hS (⋃ c, D c) (isClosed_iUnion_of_finite hDcl)
    ⟨_, hΨ.domRestrict⟩
  replace hΘ : ∀ p (hp : p ∈ ⋃ c, D c), Θ ⟨p, hDO hp⟩ = Ψ p := fun p hp => hΘ ⟨p, hp⟩
  -- neighborhoods of the intersections over which the extension is defined
  let W : Finset ι → Set S := fun J => if J ∈ K then
    ⋂ c : {c : Finset (Finset ι) // IsNonemptyChain c ∧ ∀ J' ∈ c, J' ⊆ J},
      {p | MapsTo (fun s : Finset ι → I => (p, s)) {s : Finset ι → I | ∀ J ∉ c.1, s J = 0} O} else ∅
  have hW : ∀ J, IsOpen (W J) := fun J => by
    by_cases hJ : J ∈ K
    · simp only [W, hJ, ite_true]
      refine isOpen_iInter_of_finite fun c => ?_
      exact (ContinuousMap.isOpen_setOfPred_mapsTo (isClosed_support c.1).isCompact hO).preimage
        (ContinuousMap.curry (ContinuousMap.id (S × (Finset ι → I)))).continuous
    · simp only [W, hJ, ite_false, isOpen_empty]
  have hbW : ∀ J : Finset ι, J.Nonempty → ⋂ i ∈ J, b ⁻¹' A i ⊆ W J := fun J hJ p hp => by
    have hp' : b p ∈ ⋂ i ∈ J, A i := by simpa using hp
    have hJK : J ∈ K := ⟨hJ, b p, hp'⟩
    simp only [W, hJK, ite_true]
    refine mem_iInter.2 fun c s hs => hDO (mem_iUnion.2
      ⟨Sum.inl ⟨c.1, c.2.1⟩, hs, fun J' hJ' => ?_⟩)
    exact biInter_subset_biInter_left (c.2.2 J' hJ') hp'
  obtain ⟨U, hUo, hAU, hUW⟩ := exists_isOpen_biInter_subset
    (fun i => (hcl i).preimage b.continuous) (fun J _ => hW J) hbW
  refine ⟨U, hUo, hAU, fun f hf => ?_⟩
  have hseg : ∀ (τ : I) p, (p, fun J => τ * wt (f p) J) ∈ O := fun τ p => by
    have hsK := K.support_mem (f p)
    have hpW : p ∈ W (f p).1.support := hUW _ (K.isRelLowerSet_faces hsK).1
      (mem_iInter₂.2 fun i hi => hf p i (Finsupp.mem_support_iff.1 hi))
    simp only [W, show (f p).1.support ∈ K from hsK, ite_true] at hpW
    refine mem_iInter.1 hpW ⟨supp (wt (f p)), hwch _, fun J hJ => hwJ _ J (mem_supp.1 hJ)⟩ ?_
    intro J hJ
    simp only [(hwtop (f p)).1 J hJ, mul_zero]
  have hcont : Continuous fun p : I × S =>
      Θ ⟨(p.2, fun J => p.1 * wt (f p.2) J), hseg p.1 p.2⟩ := by
    refine Θ.continuous.comp (Continuous.subtype_mk ?_ _)
    refine continuous_snd.prodMk (continuous_pi fun J => continuous_fst.mul ?_)
    exact (continuous_apply J).comp (hwc.comp (f.continuous.comp continuous_snd))
  refine ⟨⟨⟨_, hcont⟩, fun p => ?_, fun p => ?_⟩⟩
  · have h0 : (fun J => (0 : I) * wt (f p) J) = 0 := by
      funext J
      simp
    have hmem : (p, (0 : Finset ι → I)) ∈ ⋃ c, D c :=
      mem_iUnion.2 ⟨Sum.inl ⟨∅, by simp [IsNonemptyChain]⟩, fun _ _ => rfl, by simp⟩
    change Θ ⟨(p, fun J => (0 : I) * wt (f p) J), _⟩ = b p
    simp only [h0]
    rw [hΘ _ hmem]
    simp [Ψ, F0]
  · have h1 : (fun J => (1 : I) * wt (f p) J) = wt (f p) := by
      funext J
      simp
    obtain ⟨c, hc⟩ := hwC (f p)
    have hmem : (p, wt (f p)) ∈ ⋃ c, D c := mem_iUnion.2 ⟨Sum.inr c, hc⟩
    change Θ ⟨(p, fun J => (1 : I) * wt (f p) J), _⟩ = g (wt (f p))
    simp only [h1]
    rw [hΘ _ hmem]
    exact ite_eq_left (hw1 (f p))

end TopComb.ClosedCovers
