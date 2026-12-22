module

public import TopComb.Dimension.RetractExtension

/-!
# Extending a map with a dimension bound on the complement

In Theorem 1.2 of Kushkuley and Balanov, *Geometric Methods in Degree Theory for
Equivariant Maps* (p. 25), the dimension bound concerns only the complement of the
closed domain of the given map. A neighborhood extension makes it possible to use the
usual dimension bound on a closed subspace of that complement. A pointwise relation is
allowed in the gluing argument, for instance the cross-section condition.
-/

@[expose] public section

open Set Topology TopologicalSpace

namespace TopComb

universe u

variable {X : Type u} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {A U : Set X} {n : ℕ}

/-- A map satisfying a pointwise relation on a neighborhood of `A` extends from `A`
to `X` if maps satisfying the relation extend over closed subspaces of the complement.
The ambient dimension is unrestricted. -/
theorem exists_extension_of_extension_neighborhood [NormalSpace X]
    (R : X → Y → Prop) (hA : IsClosed A) (hU : IsOpen U) (hAU : A ⊆ U)
    (g : C(U, Y)) (hg : ∀ x : U, R x (g x))
    (hext : ∀ D : Set X, IsClosed D → D ⊆ Aᶜ →
      ∀ K : Set D, IsClosed K → ∀ f : C(K, Y), (∀ x : K, R x.1.1 (f x)) →
      ∃ F : C(D, Y), (∀ x : D, R x (F x)) ∧ ∀ x : K, F x = f x) :
    ∃ F : C(X, Y), (∀ x, R x (F x)) ∧ ∀ a : A, F a = g (inclusion hAU a) := by
  classical
  obtain ⟨V, ho, hAV, hVU⟩ := normal_exists_closure_subset hA hU hAU
  let D := Vᶜ
  let K : Set D := Subtype.val ⁻¹' closure V
  let f : C(K, Y) :=
    ⟨fun z => g ⟨z.1.1, hVU z.2⟩, g.continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩
  obtain ⟨G, hR, hG⟩ := hext D ho.isClosed_compl (compl_subset_compl.mpr hAV)
    K (isClosed_closure.preimage continuous_subtype_val) f (fun z => hg ⟨z.1.1, hVU z.2⟩)
  let F : X → Y := fun x =>
    if hx : x ∈ closure V then g ⟨x, hVU hx⟩ else G ⟨x, fun h => hx (subset_closure h)⟩
  have hin : ∀ x ∈ closure V, ∀ hx : x ∈ U, F x = g ⟨x, hx⟩ :=
    fun _ h _ => dite_eq_left h
  have hout (x : D) : F x = G x := by
    by_cases h : x.1 ∈ closure V
    · exact (hin x h (hVU h)).trans (hG ⟨x, h⟩).symm
    · exact dite_eq_right h
  have h1 : ContinuousOn F (closure V) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (g.continuous.comp (continuous_inclusion hVU)).congr fun x => (hin x x.2 _).symm
  have h2 : ContinuousOn F D :=
    continuousOn_iff_continuous_domRestrict.mpr (G.continuous.congr fun x => (hout x).symm)
  have hcov : closure V ∪ D = univ :=
    eq_univ_of_univ_subset ((union_compl_self V).ge.trans (union_subset_union_left _ subset_closure))
  have hc := h1.union_of_isClosed h2 isClosed_closure ho.isClosed_compl
  rw [hcov, continuousOn_univ] at hc
  refine ⟨⟨F, hc⟩, fun x => ?_, fun a => hin a (subset_closure (hAV a.2)) _⟩
  change R x (F x)
  by_cases h : x ∈ closure V
  · rw [hin x h (hVU h)]
    exact hg ⟨x, hVU h⟩
  · have hx : x ∈ D := fun h' => h (subset_closure h')
    rw [hout ⟨x, hx⟩]
    exact hR ⟨x, hx⟩

/-- A map into a neighborhood retract in a Tietze space has a neighborhood extension.
The retraction can have empty domain when the target is empty. -/
theorem exists_extension_neighborhood_of_retract [NormalSpace X]
    {E : Type*} [TopologicalSpace E] [TietzeExtension.{u} E] {e : Y → E}
    (he : Continuous e) {N : Set E} (ho : IsOpen N) (heN : range e ⊆ N)
    (r : C(N, Y)) (hre : ∀ y, r ⟨e y, heN (mem_range_self y)⟩ = y)
    (hA : IsClosed A) (f : C(A, Y)) :
    ∃ (U : Set X) (_ : IsOpen U) (h : A ⊆ U) (F : C(U, Y)),
      ∀ a : A, F (inclusion h a) = f a := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hA
    ((⟨e, he⟩ : C(Y, E)).comp f)
  have hga (a : A) : g a = e (f a) := DFunLike.congr_fun hg a
  have hs : A ⊆ g ⁻¹' N := fun a ha => by
    change g a ∈ N
    rw [hga ⟨a, ha⟩]
    exact heN (mem_range_self _)
  let g' : C(g ⁻¹' N, N) := ⟨fun z => ⟨g z, z.2⟩, by fun_prop⟩
  refine ⟨g ⁻¹' N, ho.preimage g.continuous, hs, r.comp g', fun a => ?_⟩
  exact (congrArg r (Subtype.ext (hga a))).trans (hre (f a))

/-- **Relative extension into compact ENRs.** A continuous map from a closed subset
of a paracompact Hausdorff space to a compact `(n - 1)`-connected ENR extends globally
if the complement of the subset has covering dimension at most `n`. -/
theorem exists_extension_of_hasCoveringDimLE_compl_of_isEuclideanNeighborhoodRetract
    [ParacompactSpace X] [T2Space X] [CompactSpace Y]
    (hdim : HasCoveringDimLE (Aᶜ : Set X) n)
    (hr : IsEuclideanNeighborhoodRetract Y) (hY : IsConnBelow n Y)
    (hA : IsClosed A) (f : C(A, Y)) : ∃ F : C(X, Y), ∀ a : A, F a = f a := by
  obtain ⟨m, e, N, r, he, ho, heN, hc, hre⟩ := id hr
  obtain ⟨U, hU, hs, u, hu⟩ := exists_extension_neighborhood_of_retract
    he.continuous ho heN ⟨_, hc.domRestrict⟩ hre hA f
  have hR (D : Set X) (hD : IsClosed D) (hd : D ⊆ Aᶜ)
      (K : Set D) (hK : IsClosed K) (v : C(K, Y)) (_ : ∀ _ : K, True) :
      ∃ F : C(D, Y), (∀ _ : D, True) ∧ ∀ x : K, F x = v x := by
    have : ParacompactSpace D := hD.isClosedEmbedding_subtypeVal.paracompactSpace
    obtain ⟨F, hF⟩ := exists_extension_of_hasCoveringDimLE_of_isEuclideanNeighborhoodRetract
      (hD.hasCoveringDimLE_of_subset hd hdim) hr hY hK v
    exact ⟨F, fun _ => trivial, hF⟩
  obtain ⟨F, -, hF⟩ := exists_extension_of_extension_neighborhood (fun _ _ => True) hA
    hU hs u (fun _ => trivial) hR
  exact ⟨F, fun a => (hF a).trans (hu a)⟩

end TopComb
