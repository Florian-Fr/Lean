module

public import VietorisThickening.OpenCover
public import TopComb.Nerve.LevelNSharp
public import TopComb.MetricThickening.RealizationComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Homotopy
public import TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange

@[expose] public section

/-!
# The Vietoris complex and the Vietoris thickening are weakly homotopy equivalent

For a cover `𝒰` of a metric space `X` by bounded open sets, the barycentric map
`|𝒱(𝒰)| → 𝒱^m(𝒰)` (`TopComb.ComplexThickening.toThickening`) from the weak realization of the
Vietoris complex is a weak homotopy equivalence (`isWeakHomotopyEquivalence_toThickening`).

Fix `k` and `m = 2^k + 1`, and `1 − 1/m < p < 1`. The sets `{μ : μ(U i) > p}` form an open cover of
`𝒱^m(𝒰)` whose nonempty intersections of at most `m` sets are contractible
(`IsPumpingFamily.contractibleSpace`). Their preimages form an open cover of `|𝒱(𝒰)|` with the same
property (`contractibleSpace_realization`): the barycentric map is a continuous bijection, the
contraction of Proposition 4.4 keeps supports within a finite set on each closed simplex, and on
the compact set of points supported in a finite set the barycentric map is a closed embedding
(`continuous_toRealization`). The comparison theorem of `TopComb.Nerve.LevelN` then gives
bijections on `π_k`.

Lemma 5.1 (`lemma_5_1`, `lemma_5_1_mulEquiv`) compares `π_k(𝒱^m(𝒰))` with `π_k` of the nerve of the
cover `(M̃_{U i})` of Proposition 4.4 for `0 ≤ k ≤ n − 1`, by the comparison theorem of
`TopComb.Nerve.LevelNSharp`.
-/

noncomputable section

open Set Metric Topology TopComb TopComb.FiniteProbability unitInterval AbstractSimplicialComplex
  TauCeti.SetLike

namespace VietorisThickening

universe u

section Lift

variable {X : Type*} {K : AbstractSimplicialComplex X}

/-- A law whose support is a face of `K`, as a point of the weak realization `|K|`. -/
def toRealization (μ : FiniteProbability X) (hμ : μ.weights.support ∈ K) : Realization K :=
  ⟨μ.weights, mem_realization_iff.mpr ⟨μ.weights.support, hμ, by
    simpa only [Finset.coe_image] using
      mem_standardSimplex_iff.mpr ⟨μ.nonneg, μ.total, subset_rfl⟩⟩⟩

@[simp] theorem toRealization_val (μ : FiniteProbability X) (hμ : μ.weights.support ∈ K) :
    ((toRealization μ hμ : Realization K) : X →₀ ℝ) = μ.weights := rfl

@[simp] theorem ofRealization_toRealization (μ : FiniteProbability X)
    (hμ : μ.weights.support ∈ K) :
    (ComplexThickening.ofRealization K (toRealization μ hμ)).1 = μ :=
  FiniteProbability.ext rfl

variable [MetricSpace X]

/-- A map into the laws on the faces of `K`, defined on a parameter space times an open subset of
`|K|`, lifts continuously to `|K|` when it maps the points of each closed simplex to laws supported
in a fixed finite set. -/
theorem continuous_toRealization {P : Type*} [TopologicalSpace P] [LocallyCompactSpace P]
    {A : Set (Realization K)} (hA : IsOpen A) (Φ : P × A → FiniteProbability X)
    (hΦ : Continuous Φ) (hK : ∀ q, (Φ q).weights.support ∈ K)
    (hsupp : ∀ ρ : Finset X, ∃ τ : Finset X, ∀ q : P × A,
      (q.2 : X →₀ ℝ).support ⊆ ρ → (Φ q).weights.support ⊆ τ) :
    Continuous fun q => toRealization (Φ q) (hK q) := by
  rw [continuous_prod_subtype_iff_faceInclusion_of_isOpen hA]
  intro ρ
  obtain ⟨τ, hτ⟩ := hsupp ρ.1
  set C := {x : Realization K | (x.1.support : Set X) ⊆ τ}
  have : CompactSpace C :=
    isCompact_iff_compactSpace.mp (isCompact_setOf_support_subset K _ τ.finite_toSet)
  have he : IsClosedEmbedding fun x : C => ComplexThickening.ofRealization K x.1 :=
    ((ComplexThickening.continuous_ofRealization K).comp continuous_subtype_val).isClosedEmbedding
      fun x y h => Subtype.ext ((ComplexThickening.ofRealization_bijective K).1 h)
  have hΦρ : Continuous fun p : P × (faceInclusion K ρ ⁻¹' A) =>
      Φ (p.1, ⟨faceInclusion K ρ p.2, p.2.2⟩) :=
    hΦ.comp (continuous_fst.prodMk
      (((continuous_faceInclusion K ρ).comp (continuous_subtype_val.comp continuous_snd)).subtype_mk
        _))
  have hmem : ∀ p : P × (faceInclusion K ρ ⁻¹' A),
      toRealization (Φ (p.1, ⟨faceInclusion K ρ p.2, p.2.2⟩)) (hK _) ∈ C := fun p => by
    refine Finset.coe_subset.mpr (hτ _ ?_)
    change (faceInclusion K ρ p.2.1 : X →₀ ℝ).support ⊆ ρ.1
    rw [faceInclusion_val]
    exact StandardSimplex.support_subset _
  have hc : Continuous fun p : P × (faceInclusion K ρ ⁻¹' A) => (⟨_, hmem p⟩ : C) := by
    rw [he.continuous_iff]
    exact (hΦρ.subtype_mk fun p => hK _).congr fun p =>
      Subtype.ext (by simp)
  exact continuous_subtype_val.comp hc

variable {S : Set (FiniteProbability X)}

/-- The points of `|K|` whose laws lie in `S`. -/
abbrev realizationPreimage (K : AbstractSimplicialComplex X) (S : Set (FiniteProbability X)) :
    Set (Realization K) :=
  {x | (ComplexThickening.ofRealization K x).1 ∈ S}

omit [MetricSpace X] in
theorem toRealization_mem_realizationPreimage {μ : FiniteProbability X}
    (hμ : μ.weights.support ∈ K) (h : μ ∈ S) : toRealization μ hμ ∈ realizationPreimage K S := by
  simpa [realizationPreimage] using h

/-- A continuous family of laws in `S` that keeps supports within a fixed finite set on each closed
simplex, as a map into the points of `|K|` whose laws lie in `S`. -/
def liftMap (hSK : ∀ μ ∈ S, μ.weights.support ∈ K) (hSo : IsOpen (realizationPreimage K S))
    (Φ : I × realizationPreimage K S → FiniteProbability X) (hΦ : Continuous Φ)
    (hΦS : ∀ q, Φ q ∈ S)
    (hsupp : ∀ ρ : Finset X, ∃ τ : Finset X, ∀ q : I × realizationPreimage K S,
      (q.2 : X →₀ ℝ).support ⊆ ρ → (Φ q).weights.support ⊆ τ) :
    C(I × realizationPreimage K S, realizationPreimage K S) where
  toFun q := ⟨toRealization (Φ q) (hSK _ (hΦS q)),
    toRealization_mem_realizationPreimage _ (hΦS q)⟩
  continuous_toFun := (continuous_toRealization hSo Φ hΦ _ hsupp).subtype_mk _

/-- Let `S` be a set of laws on the faces of `K` with open preimage in `|K|`, and let `a` be a
map, continuous on `S`, that does not enlarge supports. If the linear homotopies from `μ` to
`a(μ)` and from `a(μ)` to a Dirac mass stay in `S`, the preimage of `S` in `|K|` is
contractible. -/
theorem contractibleSpace_realization (hSK : ∀ μ ∈ S, μ.weights.support ∈ K)
    (hSo : IsOpen (realizationPreimage K S)) {w : X} (a : FiniteProbability X → FiniteProbability X)
    (hw : dirac w ∈ S) (ha : ContinuousOn a S)
    (has : ∀ μ, (a μ).weights.support ⊆ μ.weights.support)
    (h1 : ∀ μ ∈ S, ∀ t : I, mix t μ (a μ) ∈ S) (h2 : ∀ μ ∈ S, ∀ t : I, mix t (a μ) (dirac w) ∈ S) :
    ContractibleSpace (realizationPreimage K S) := by
  classical
  set A := realizationPreimage K S
  let law : A → FiniteProbability X := fun x => (ComplexThickening.ofRealization K x.1).1
  have hlaw : Continuous law := continuous_subtype_val.comp
    ((ComplexThickening.continuous_ofRealization K).comp continuous_subtype_val)
  have hal : Continuous fun x : A => a (law x) := ha.comp_continuous hlaw fun x => x.2
  have hsupp_law (x : A) : (law x).weights.support = (x : X →₀ ℝ).support := rfl
  have hc1 : Continuous fun q : I × A => mix q.1 (law q.2) (a (law q.2)) := by
    have h : Continuous fun q : I × A => (q.1, law q.2, a (law q.2)) :=
      continuous_fst.prodMk ((hlaw.comp continuous_snd).prodMk (hal.comp continuous_snd))
    have h2 := (FiniteProbability.continuous_mix (X := X)).comp h
    exact h2
  have hc2 : Continuous fun q : I × A => mix q.1 (a (law q.2)) (dirac w) := by
    have h : Continuous fun q : I × A => (q.1, a (law q.2), dirac w) :=
      continuous_fst.prodMk ((hal.comp continuous_snd).prodMk continuous_const)
    have h2 := (FiniteProbability.continuous_mix (X := X)).comp h
    exact h2
  let L1 := liftMap hSK hSo _ hc1 (fun q => h1 _ q.2.2 q.1) fun ρ => ⟨ρ, fun q hq => by
    refine Finset.coe_subset.mp ((support_mix_subset _ _ _).trans (union_subset ?_ ?_))
    · rw [hsupp_law]; exact Finset.coe_subset.mpr hq
    · exact (Finset.coe_subset.mpr (has _)).trans (by rw [hsupp_law]; exact_mod_cast hq)⟩
  let L2 := liftMap hSK hSo _ hc2 (fun q => h2 _ q.2.2 q.1) fun ρ => ⟨insert w ρ, fun q hq => by
    refine Finset.coe_subset.mp ((support_mix_subset _ _ _).trans (union_subset ?_ ?_))
    · refine (Finset.coe_subset.mpr ((has _).trans ?_)).trans
        (Finset.coe_subset.mpr (Finset.subset_insert w ρ))
      rw [hsupp_law]; exact hq
    · rw [support_dirac]; simp⟩
  let g : C(A, A) :=
    ⟨fun x => L1 (1, x), L1.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have e1 : (ContinuousMap.id A).Homotopic g := ⟨{
    toFun := L1
    continuous_toFun := L1.continuous
    map_zero_left := fun x => Subtype.ext (Subtype.ext (by
      change (mix 0 (law x) (a (law x))).weights = _
      rw [mix_zero]
      rfl))
    map_one_left := fun x => rfl }⟩
  have e2 : g.Homotopic (ContinuousMap.const A ⟨toRealization (dirac w) (hSK _ hw),
      toRealization_mem_realizationPreimage _ hw⟩) := ⟨{
    toFun := L2
    continuous_toFun := L2.continuous
    map_zero_left := fun x => Subtype.ext (Subtype.ext (by
      change (mix 0 (a (law x)) (dirac w)).weights = (mix 1 (law x) (a (law x))).weights
      rw [mix_zero, mix_one]))
    map_one_left := fun x => Subtype.ext (Subtype.ext (by
      change (mix 1 (a (law x)) (dirac w)).weights = (dirac w).weights
      rw [mix_one])) }⟩
  rw [contractible_iff_id_nullhomotopic]
  exact ⟨_, e1.trans e2⟩

end Lift

section Main

variable {X : Type u} [MetricSpace X]

/-- The barycentric map `|𝒱(𝒰)| → 𝒱^m(𝒰)` is a weak homotopy equivalence for a cover by nonempty
bounded open sets indexed in the universe of `X`. -/
theorem isWeakHomotopyEquivalence_toThickening_of_nonempty {ι : Type u} (U : ι → Set X)
    (hU : ⋃ i, U i = univ) (hUo : ∀ i, IsOpen (U i)) (hB : ∀ i, Bornology.IsBounded (U i))
    (hne : ∀ i, (U i).Nonempty) :
    (ComplexThickening.toThickening (vietorisComplex U hU)).IsWeakHomotopyEquivalence := by
  classical
  set K := vietorisComplex U hU
  set f := ComplexThickening.toThickening K
  have hsurj : Function.Surjective f := (ComplexThickening.ofRealization_bijective K).2
  refine ⟨fun y => ?_, fun n x => ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨x, Joined.refl _⟩
  set m := 2 ^ Fintype.card (Fin n) + 1
  have hm1 : 1 ≤ m := Nat.le_add_left 1 _
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  set p : ℝ := 1 - 1 / (2 * m)
  have hp1 : p < 1 := by
    have : 0 < 1 / (2 * (m : ℝ)) := by positivity
    linarith
  have hpm : 1 - 1 / (m : ℝ) < p := by
    have : 1 / (2 * (m : ℝ)) < 1 / m := one_div_lt_one_div_of_lt hmpos (by linarith)
    linarith
  have hV := isPumpingFamily_massGt (hU := hU) hUo hp1
  let W : ι → Set (Thickening U hU) := fun i => Subtype.val ⁻¹' massGt U hU p i
  have hW : ∀ i, (W i).Nonempty := fun i => by
    obtain ⟨x, hx⟩ := hne i
    have hx' := hV.M_subset i (dirac_mem_M.mpr hx)
    exact ⟨⟨dirac x, hV.subset_thick i hx'⟩, hx'⟩
  have hcov : ∀ y, ∃ i, y ∈ W i := fun y =>
    mem_iUnion.mp (hV.iUnion_eq_univ.symm ▸ mem_univ y : y ∈ ⋃ i, W i)
  refine TopComb.Nerve.bijective_homotopyGroupMap_of_levelN (W := W) (hW := hW) (f := f)
    (fun i => hV.isOpen i) hcov hsurj (Fin n) le_rfl
    (fun τ hτ hτm h => hV.contractibleSpace hUo hB hm1 hpm hτ hτm h) (fun τ hτ hτm h => ?_) x
  have hset : (⋂ i ∈ τ, f ⁻¹' W i) = realizationPreimage K (⋂ i ∈ τ, massGt U hU p i) := by
    ext x
    simp only [mem_iInter, mem_preimage, mem_ofPred_eq, W, f, realizationPreimage]
    rfl
  rw [hset] at h ⊢
  obtain ⟨x, hx⟩ := h
  obtain ⟨w, a, hw, hac, has, h1, h2⟩ := hV.exists_contraction hUo hB hm1 hpm hτ hτm ⟨_, hx⟩
  have hSo : IsOpen (Subtype.val ⁻¹' (⋂ i ∈ τ, massGt U hU p i) : Set (Thickening U hU)) := by
    rw [← IsPumpingFamily.preimage_biInter]
    exact isOpen_biInter_finset fun i _ => hV.isOpen i
  exact contractibleSpace_realization (fun μ hμ => hV.iInter_subset_thick hτ hμ)
    (hSo.preimage (ComplexThickening.continuous_ofRealization K)) a hw hac has h1 h2

/-- **The Vietoris complex and the Vietoris thickening.** For a cover `𝒰` of `X` by bounded open
sets, the barycentric map `|𝒱(𝒰)| → 𝒱^m(𝒰)` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_toThickening {ι : Type*} (U : ι → Set X)
    (hU : ⋃ i, U i = univ) (hUo : ∀ i, IsOpen (U i)) (hB : ∀ i, Bornology.IsBounded (U i)) :
    (ComplexThickening.toThickening (vietorisComplex U hU)).IsWeakHomotopyEquivalence := by
  -- Reindex by the nonempty sets of the cover, which lie in the universe of `X`.
  let U' : {V : Set X // V.Nonempty ∧ ∃ i, U i = V} → Set X := Subtype.val
  have hU' : ⋃ V, U' V = univ := eq_univ_of_forall fun x => by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hU ▸ mem_univ x : x ∈ ⋃ i, U i)
    exact mem_iUnion.mpr ⟨⟨U i, ⟨x, hi⟩, i, rfl⟩, hi⟩
  have hK : vietorisComplex U' hU' = vietorisComplex U hU := by
    ext ρ
    change ρ ∈ vietorisComplex _ _ ↔ ρ ∈ vietorisComplex _ _
    rw [mem_vietorisComplex, mem_vietorisComplex]
    refine and_congr_right fun hρ => ⟨?_, ?_⟩
    · rintro ⟨⟨V, _, i, rfl⟩, hV⟩
      exact ⟨i, hV⟩
    · rintro ⟨i, h⟩
      obtain ⟨x, hx⟩ := hρ
      exact ⟨⟨U i, ⟨x, h hx⟩, i, rfl⟩, h⟩
  have key : ∀ K₁ K₂ : AbstractSimplicialComplex X, K₁ = K₂ →
      (ComplexThickening.toThickening K₁).IsWeakHomotopyEquivalence →
      (ComplexThickening.toThickening K₂).IsWeakHomotopyEquivalence := by
    rintro _ _ rfl h
    exact h
  refine key _ _ hK (isWeakHomotopyEquivalence_toThickening_of_nonempty U' hU' ?_ ?_ ?_)
  · rintro ⟨V, -, i, rfl⟩
    exact hUo i
  · rintro ⟨V, -, i, rfl⟩
    exact hB i
  · exact fun V => V.2.1

end Main

section HomotopyGroups

/-- Isomorphic homotopy groups in the sense of the paper: a bijection of the path components
such that the homotopy groups in positive dimensions at points of corresponding components are
isomorphic. -/
def HomotopyGroupsIso (Y Y' : Type*) [TopologicalSpace Y] [TopologicalSpace Y'] : Prop :=
  ∃ e : ZerothHomotopy Y ≃ ZerothHomotopy Y', ∀ (y : Y) (y' : Y'),
    e (ZerothHomotopy.mk y) = ZerothHomotopy.mk y' →
      ∀ k : ℕ, Nonempty (HomotopyGroup (Fin (k + 1)) Y y ≃* HomotopyGroup (Fin (k + 1)) Y' y')

/-- A weak homotopy equivalence `Y' → Y` gives isomorphic homotopy groups. -/
theorem homotopyGroupsIso_of_isWeakHomotopyEquivalence {Y Y' : Type*} [TopologicalSpace Y]
    [TopologicalSpace Y'] {f : C(Y', Y)} (hf : f.IsWeakHomotopyEquivalence) :
    HomotopyGroupsIso Y Y' := by
  let g : ZerothHomotopy Y' → ZerothHomotopy Y :=
    ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (f x))
      fun _ _ γ => ZerothHomotopy.sound (γ.map f.continuous)
  have hg : Function.Bijective g := by
    refine ⟨fun a b h => ?_, fun y => ?_⟩
    · induction a with | mk a => ?_
      induction b with | mk b => ?_
      have hab : Joined (f a) (f b) := Quotient.exact h
      exact ZerothHomotopy.sound (hf.joined_iff.mp hab).somePath
    · induction y with | mk y => ?_
      obtain ⟨x, hx⟩ := hf.exists_joined y
      exact ⟨ZerothHomotopy.mk x, ZerothHomotopy.sound hx.somePath⟩
  refine ⟨(Equiv.ofBijective g hg).symm, fun y y' h k => ?_⟩
  have h' : ZerothHomotopy.mk y = ZerothHomotopy.mk (f y') := by
    rw [← (Equiv.ofBijective g hg).apply_symm_apply (ZerothHomotopy.mk y), h]
    rfl
  have hJ : Joined y (f y') := Quotient.exact h'
  exact ⟨(TauCeti.homotopyGroupMulEquivOfPath hJ.somePath).trans
    (MulEquiv.ofBijective (HomotopyGroup.mapHom f rfl) (hf.bijective (k + 1) y')).symm⟩

variable {X : Type u} [MetricSpace X]

/-- **Theorem 1.** For a uniformly bounded open cover `𝒰` of `X`, the Vietoris thickening
`𝒱^m(𝒰)` and the Vietoris complex `𝒱(𝒰)` have isomorphic homotopy groups. -/
theorem theorem_1 {ι : Type*} {U : ι → Set X} (hU : ⋃ i, U i = univ) (hUo : ∀ i, IsOpen (U i))
    (hb : UniformlyBounded U) :
    HomotopyGroupsIso (Thickening U hU) (Realization (vietorisComplex U hU)) := by
  obtain ⟨D, hD⟩ := hb
  exact homotopyGroupsIso_of_isWeakHomotopyEquivalence
    (isWeakHomotopyEquivalence_toThickening U hU hUo fun i =>
      Metric.isBounded_iff.mpr ⟨D, fun x hx y hy => hD i x hx y hy⟩)

/-- For a complex `K` that is the Vietoris complex of a cover by bounded open sets, `K^m` and the
weak realization `|K|` have isomorphic homotopy groups. -/
theorem homotopyGroupsIso_of_eq_vietorisComplex {ι : Type*} {U : ι → Set X}
    (hU : ⋃ i, U i = univ) (hUo : ∀ i, IsOpen (U i)) (hB : ∀ i, Bornology.IsBounded (U i))
    {K : AbstractSimplicialComplex X} (hK : vietorisComplex U hU = K) :
    HomotopyGroupsIso (ComplexThickening K) (Realization K) := by
  subst hK
  exact homotopyGroupsIso_of_isWeakHomotopyEquivalence
    (isWeakHomotopyEquivalence_toThickening U hU hUo hB)

/-- **Theorem 1 for Vietoris–Rips complexes.** For `r > 0`, the Vietoris–Rips thickening
`VR^m(X; r)` and the Vietoris–Rips complex `VR(X; r)` have isomorphic homotopy groups. -/
theorem theorem_1_vietorisRips {r : ℝ} (hr : 0 < r) :
    HomotopyGroupsIso (ComplexThickening (vietorisRipsLtComplex X hr))
      (Realization (vietorisRipsLtComplex X hr)) :=
  homotopyGroupsIso_of_eq_vietorisComplex _ (fun i => i.2.1) (fun i => i.2.2.1)
    (vietorisComplex_ripsCover hr)

/-- **Theorem 1 for Čech complexes.** For `r > 0`, the Čech thickening `Č^m(X; r)` and the Čech
complex `Č(X; r)` have isomorphic homotopy groups. -/
theorem theorem_1_cech {r : ℝ} (hr : 0 < r) :
    HomotopyGroupsIso (ComplexThickening (cechLtComplex X hr)) (Realization (cechLtComplex X hr)) :=
  homotopyGroupsIso_of_eq_vietorisComplex _ (fun _ => isOpen_ball) (fun _ => isBounded_ball)
    (vietorisComplex_ballCover hr)

end HomotopyGroups

section Lemma51

variable {X : Type u} [MetricSpace X] {ι : Type u} {U : ι → Set X} {hU : ⋃ i, U i = univ}

/-- **Lemma 5.1.** Let `𝒰` be a cover of `X` by nonempty bounded open sets, `n ≥ 1`,
`1 − 1/n < p < 1`, and let the sets `M̃_{U i}` be built with any admissible radii. Then for
`0 ≤ k ≤ n − 1`, `π_k(𝒱^m(𝒰), μ)` is in bijection with `π_k` of the realization of the nerve of
the cover `(M̃_{U i})` at the vertex of any `M̃_{U i}` containing `μ`. -/
theorem lemma_5_1 (hUo : ∀ i, IsOpen (U i)) (hB : ∀ i, Bornology.IsBounded (U i)) {n : ℕ}
    {p : ℝ} (hpn : 1 - 1 / (n : ℝ) < p) (hp1 : p < 1)
    {r : ι → FiniteProbability X → ℝ} (hr : ∀ i, IsAdmissibleRadius (U i) p (r i))
    (hne : ∀ i, (U i).Nonempty) (k : ℕ) (hk : k + 1 ≤ n)
    {μ : Thickening U hU} {i₀ : ι} (hμ : μ ∈ mTildeOpen U hU r i₀) :
    Nonempty (HomotopyGroup (Fin k) (Thickening U hU) μ ≃
      HomotopyGroup (Fin k)
        (nerve (mTildeOpen U hU r) (nonempty_mTildeOpen r hne)).Realization
        (TopComb.Nerve.nerveVertex _ _ (TopComb.Nerve.singleton_mem_nerve _ _ hμ))) := by
  have P := proposition_4_4 (hU := hU) hUo hB ((Nat.le_add_left 1 _).trans hk) hpn hp1 hr
  exact TopComb.Nerve.nonempty_equiv_homotopyGroup_nerve_sharp _ (nonempty_mTildeOpen r hne)
    P.1 (fun y => mem_iUnion.mp (P.2.1.symm ▸ mem_univ y)) (Fin k) (by rwa [Fintype.card_fin])
    (fun τ hτ hτn h => (P.2.2.2.2.2 τ hτ hτn).2 h) hμ

/-- **Lemma 5.1** in positive dimensions `1 ≤ k + 1 ≤ n − 1`: the bijection is a group
isomorphism. -/
theorem lemma_5_1_mulEquiv (hUo : ∀ i, IsOpen (U i)) (hB : ∀ i, Bornology.IsBounded (U i))
    {n : ℕ} {p : ℝ} (hpn : 1 - 1 / (n : ℝ) < p) (hp1 : p < 1)
    {r : ι → FiniteProbability X → ℝ} (hr : ∀ i, IsAdmissibleRadius (U i) p (r i))
    (hne : ∀ i, (U i).Nonempty) (k : ℕ) (hk : k + 2 ≤ n)
    {μ : Thickening U hU} {i₀ : ι} (hμ : μ ∈ mTildeOpen U hU r i₀) :
    Nonempty (HomotopyGroup (Fin (k + 1)) (Thickening U hU) μ ≃*
      HomotopyGroup (Fin (k + 1))
        (nerve (mTildeOpen U hU r) (nonempty_mTildeOpen r hne)).Realization
        (TopComb.Nerve.nerveVertex _ _ (TopComb.Nerve.singleton_mem_nerve _ _ hμ))) := by
  have P := proposition_4_4 (hU := hU) hUo hB ((Nat.le_add_left 1 _).trans hk) hpn hp1 hr
  exact TopComb.Nerve.nonempty_mulEquiv_homotopyGroup_nerve_sharp _ (nonempty_mTildeOpen r hne)
    P.1 (fun y => mem_iUnion.mp (P.2.1.symm ▸ mem_univ y)) (Fin (k + 1))
    (by rw [Fintype.card_fin]; omega)
    (fun τ hτ hτn h => (P.2.2.2.2.2 τ hτ hτn).2 h) hμ

end Lemma51

end VietorisThickening
