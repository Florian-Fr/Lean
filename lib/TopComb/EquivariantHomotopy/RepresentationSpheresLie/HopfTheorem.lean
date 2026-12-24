module

public import TopComb.EquivariantHomotopy.RepresentationSpheresLie.HopfAssumptions
public import TopComb.EquivariantRetracts.StrataExtension.SphereExtension

/-!
# The equivariant Hopf theorem for maps `S^V → Y`, for compact Lie groups

Let `G` be a compact Lie group, `V` a finite-dimensional real representation and `Y` a `G`-space
which satisfies the assumptions `TopComb.SphereHopfAssumptions`: `Y^K` is `(dim V^K - 1)`-connected
for the isotropy groups `K` of `S^V`, and if `WK` is finite and `n = dim V^K > 0`, the group
`πₙ(Y^K)` is zero or infinite cyclic, in the second case with the same action of `WK` on
`Hⁿ((S^V)^K; ℤ)` and `Hⁿ(Y^K; ℤ)`. This is T. tom Dieck, *Transformation Groups*, II (4.11),
pp. 126–127, for `X = S^V` and `n(K) = dim V^K`. The book uses a `G`-complex. Here `S^V` is a
`G`-ENR, and the induction over the orbit types uses for finite `WK` the relative `WK`-complex
`((S^V)^K, D)` in `TopComb.exists_weylComplex_onePoint` and for infinite `WK` the extension theorem
for one orbit type in `TopComb.exists_homotopy_extension_onePoint_of_infinite`.

* `TopComb.SphereHopfAssumptions.homotopyExtends`: extension of an equivariant homotopy on a closed
  invariant subspace `A` to the points with orbit type in an upper set.
* `TopComb.SphereHopfAssumptions.isGHomotopic_iff` and `isPointedGHomotopic_iff`: (4.11)(iv), free
  and pointed.
* `TopComb.SphereHopfAssumptions.degree_modEq_of_homotopyExtends`, `degree_modEq_of_eq`:
  (4.11)(iii).
* `TopComb.SphereHopfAssumptions.exists_degree_eq`: (4.11)(ii), the realization of degrees.
* `TopComb.SphereHopfAssumptions.exists_gMap`: (4.11)(i).
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint unitInterval MulAction

namespace TopComb

variable {G : Type} [Group G] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] {Y : Type}
  [TopologicalSpace Y] [MulAction G Y] [TopologicalSpace G]

/-! ### Upper sets of orbit types -/

section Upper

variable [CompactSpace G] [IsTopologicalGroup G] {K : Subgroup G}

/-- Adding the type of a closed subgroup `K` to an upper set which contains all larger types gives
an upper set. -/
theorem isUpperSet_insert_of_lt {Φ : Set (OrbitType G)} (hΦ : IsUpperSet Φ)
    (hK : IsClosed (K : Set G)) (h : ∀ τ, OrbitType.mk K < τ → τ ∈ Φ) :
    IsUpperSet (insert (OrbitType.mk K) Φ) := by
  rintro τ τ' hτ (rfl | hτ')
  · by_cases h' : τ' ≤ OrbitType.mk K
    · obtain ⟨L, rfl⟩ := orbitType_mk_surjective τ'
      exact .inl (orbitType_mk_eq_of_le_of_le hK hτ h').symm
    · exact .inr (h τ' (lt_of_le_not_ge hτ h'))
  · exact .inr (hΦ hτ hτ')

/-- The subgroups which contain a closed subgroup `K` properly have a larger orbit type. -/
theorem orbitType_mk_lt_mk_of_lt {L : Subgroup G} (hK : IsClosed (K : Set G)) (h : K < L) :
    OrbitType.mk K < OrbitType.mk L := by
  refine lt_of_le_not_ge (orbitType_mk_mono h.le) fun h' ↦ h.ne' ?_
  obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 (orbitType_mk_eq_of_le_of_le hK
    (orbitType_mk_mono h.le) h').symm
  exact eq_of_le_of_map_conj_eq hK h.le ha

end Upper

namespace SphereHopfAssumptions

variable [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G Y] [ContinuousSMul G V]
  (P : SphereHopfAssumptions G V Y) (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)

omit [FiniteDimensional ℝ V] [SMulCommClass G ℝ V] [NormedSpace ℝ V] [IsTopologicalGroup G]
  [CompactSpace G] [ContinuousSMul G V] [TopologicalSpace G] in
/-- The points of `(S^V)^K` in `A` or with orbit type in `Φ`, if `Φ` contains the types of the
groups larger than `K`, but not the type of `K`. -/
theorem _root_.TopComb.preimage_withTypesIn_eq {A : SubMulAction G (OnePoint V)}
    {Φ : Set (OrbitType G)} {K : Subgroup G} (hK : OrbitType.mk K ∉ Φ)
    (hK' : ∀ L, K < L → OrbitType.mk L ∈ Φ) :
    ((↑) ⁻¹' (withTypesIn A Φ : Set (OnePoint V)) : Set (fixedPoints K (OnePoint V))) =
      fixedSphereSingularPart K (A : Set (OnePoint V)) := by
  ext y
  refine or_congr Iff.rfl ⟨fun h h' ↦ hK ?_, fun h ↦ ?_⟩
  · rw [← h']
    exact h
  · exact hK' _ (lt_of_le_of_ne (fun k hk ↦ y.2 ⟨k, hk⟩) (Ne.symm h))

section Homotopy

variable {A : SubMulAction G (OnePoint V)} (hA : IsClosed (A : Set (OnePoint V)))
  (hAG : IsGENR G A) {𝒮 : Set (Submodule ℝ V)}
  (h𝒮 : IsSubspaceArrangement (A : Set (OnePoint V)) 𝒮)
  (O : HopfOrientationOn (degreeSupport (OnePoint V) Y (sphereFixedDim G V))
      (OnePoint V) Y (sphereFixedDim G V))

include P hG hA hAG h𝒮

/-- **The induction for II(4.11)(iv).** Let `A` be a closed invariant subspace of `S^V` which is a
`G`-ENR and for which `A ∩ V` is the union of the finite set `𝒮` of linear subspaces, and let `Φ` be
an upper set of orbit types. Let `f₀`, `f₁ : S^V → Y` be `G`-maps and `h` a `G`-homotopy between
their restrictions to `A`. For the isotropy groups `K` of points outside `A` with type in `Φ`, for
which `WK` is finite and `πₙ(Y^K) ≠ 0`, `n = dim V^K`, suppose `n > 0` and `d(f₀^K) = d(f₁^K)`, and
that the points of `(S^V)^K` in `A` or with larger isotropy group have codimension at least `2`.
Then `h` extends to a `G`-homotopy on the points in `A` or with type in `Φ`. -/
theorem homotopyExtends (f₀ f₁ : GMap G (OnePoint V) Y) {h : C(A × I, Y)}
    (hh : ∀ (g : G) (a : A) t, h (g • a, t) = g • h (a, t)) (h0 : ∀ a, h (a, 0) = f₀.1 a)
    (h1 : ∀ a, h (a, 1) = f₁.1 a) {Φ : Set (OrbitType G)} (hΦ : IsUpperSet Φ)
    (hdim : ∀ x ∉ A, orbitTypeOf G x ∈ Φ →
      ∀ hs : stabilizer G x ∈ weylSupport (OnePoint V) Y (sphereFixedDim G V),
        ∃ hp : 0 < sphereFixedDim G V (stabilizer G x),
          HasCodimGap (A : Set (OnePoint V)) 𝒮 (stabilizer G x) 2 ∧
          O.degree f₀ ⟨_, hs, hp⟩ = O.degree f₁ ⟨_, hs, hp⟩) :
    HomotopyExtends f₀.1 f₁.1 h (withTypesIn A Φ) := by
  have := hG.isTopologicalGroup
  have hM := isGENR_onePoint G V
  refine hM.withTypesIn_induction hG (P := HomotopyExtends f₀.1 f₁.1 h)
    ⟨h, hh, h0, h1, fun _ _ _ ↦ rfl⟩ hΦ fun x Φ' hxA hΦ' _ hxΦ hxΦ' hlt hP ↦ ?_
  have hK : stabilizer G x ∈ isotropyTypes G (OnePoint V) := ⟨x, rfl⟩
  have hKc := isClosed_of_mem_isotropyTypes hK
  have h2 := hM.withTypesIn hG hA hAG hΦ'
  have hins := isUpperSet_insert_of_lt hΦ' hKc hlt
  have h3 := hM.withTypesIn hG hA hAG hins
  have hlt' : ∀ L, stabilizer G x < L → OrbitType.mk L ∈ Φ' := fun L hL ↦
    hlt _ (orbitType_mk_lt_mk_of_lt hKc hL)
  have hB (y : OnePoint V) : y ∈ withTypesIn A (insert (orbitTypeOf G x) Φ') ↔
      y ∈ withTypesIn A Φ' ∨ orbitTypeOf G y = orbitTypeOf G x := by
    rw [mem_withTypesIn, mem_withTypesIn, mem_insert_iff]
    tauto
  rcases finite_or_infinite (NormalizerQuotient (stabilizer G x)) with hW | hW
  · refine HomotopyExtends.of_fixedPoints f₀.2 f₁.2 (fun _ hy ↦ Or.inl hy) h2.1
      (isClosed_fixedPoints_of_subgroup (stabilizer G x))
      (fun y hy hy' ↦ stabilizer_eq_of_notMem_withTypesIn hlt' hy hy') hB ?_ hP
    rw [preimage_withTypesIn_eq hxΦ' hlt']
    exact P.exists_weylHomotopy hG hA (fun g y ↦ A.smul_mem g) h𝒮 O hK hW f₀ f₁ (hdim x hxA hxΦ)
  · obtain ⟨H', h4, h5, h6, h7⟩ := hP
    have hBt : ∀ y ∈ withTypesIn A (insert (orbitTypeOf G x) Φ'), y ∉ withTypesIn A Φ' →
        orbitTypeOf G y = orbitTypeOf G x := fun y hy hy' ↦ ((hB y).1 hy).resolve_left hy'
    obtain ⟨H, h8, h9, h10, h11⟩ := exists_homotopy_extension_onePoint_of_infinite hG
      (A := withTypesIn A Φ') (B := withTypesIn A (insert (orbitTypeOf G x) Φ'))
      (fun y hy ↦ (hB y).2 (.inl hy)) h2.1 h3.1 h2.2 h3.2
      (fun y hy hy' ↦ by
        obtain ⟨e⟩ := nonempty_mulEquiv_normalizerQuotient (hBt y hy hy')
        exact e.toEquiv.infinite_iff.2 hW)
      (fun y _ _ ↦ P.connected _ ⟨y, rfl⟩)
      (f₀.1.comp ⟨Subtype.val, continuous_subtype_val⟩)
      (f₁.1.comp ⟨Subtype.val, continuous_subtype_val⟩) (fun g y ↦ f₀.2 g y) (fun g y ↦ f₁.2 g y)
      H' h4 h5 h6
    exact ⟨H, h8, h9, h10, fun a _ t ↦ (h11 ⟨a, .inl a.2⟩ t).trans (h7 a _ t)⟩

/-- **Theorem II(4.11)(iv) relative to `A`.** With the assumptions of the preceding theorem for all
orbit types, `h` extends to a `G`-homotopy from `f₀` to `f₁`. -/
theorem exists_homotopy_extension (f₀ f₁ : GMap G (OnePoint V) Y) {h : C(A × I, Y)}
    (hh : ∀ (g : G) (a : A) t, h (g • a, t) = g • h (a, t)) (h0 : ∀ a, h (a, 0) = f₀.1 a)
    (h1 : ∀ a, h (a, 1) = f₁.1 a)
    (hdim : ∀ x ∉ A, ∀ hs : stabilizer G x ∈ weylSupport (OnePoint V) Y (sphereFixedDim G V),
        ∃ hp : 0 < sphereFixedDim G V (stabilizer G x),
          HasCodimGap (A : Set (OnePoint V)) 𝒮 (stabilizer G x) 2 ∧
          O.degree f₀ ⟨_, hs, hp⟩ = O.degree f₁ ⟨_, hs, hp⟩) :
    ∃ F : C(I × OnePoint V, Y), (∀ (g : G) t x, F (t, g • x) = g • F (t, x)) ∧
      (∀ x, F (0, x) = f₀.1 x) ∧ (∀ x, F (1, x) = f₁.1 x) ∧ ∀ (a : A) t, F (t, a) = h (a, t) := by
  obtain ⟨H, h2, h3, h4, h5⟩ := P.homotopyExtends hG hA hAG h𝒮 O f₀ f₁ hh h0 h1 isUpperSet_univ
    fun x hx _ ↦ hdim x hx
  exact ⟨H.comp ⟨fun p ↦ (⟨p.2, .inr trivial⟩, p.1), by fun_prop⟩, fun g t x ↦ h2 g ⟨x, _⟩ t,
    fun x ↦ h3 ⟨x, _⟩, fun x ↦ h4 ⟨x, _⟩, fun a t ↦ h5 a _ t⟩

omit hAG in
/-- **Theorem II(4.11)(iii).** Let `K` be an isotropy group of `S^V` with `WK` finite,
`dim V^K > 0` and `πₙ(Y^K) ≠ 0`, `n = dim V^K`. If the restrictions of `f₀` and `f₁` to the points
in `A` or with orbit type in `Φ` are `G`-homotopic, where `Φ` contains the types of all groups
larger than `K`, then `d(f₀^K) ≡ d(f₁^K)` modulo `|WK|`. -/
theorem degree_modEq_of_homotopyExtends (f₀ f₁ : GMap G (OnePoint V) Y) {h : C(A × I, Y)}
    {Φ : Set (OrbitType G)} (K : degreeSupport (OnePoint V) Y (sphereFixedDim G V))
    (hΦ : ∀ L, K.1 < L → OrbitType.mk L ∈ Φ)
    (hP : HomotopyExtends f₀.1 f₁.1 h (withTypesIn A Φ)) :
    O.degree f₀ K ≡ O.degree f₁ K [ZMOD Nat.card (NormalizerQuotient K.1)] := by
  classical
  obtain ⟨E, hEG, hE0, hE1, -⟩ := hP
  have hsub : ∀ y ∈ fixedSphereSingularPart K.1 (A : Set (OnePoint V)),
      (y : OnePoint V) ∈ withTypesIn A Φ := fun y hy ↦ hy.imp id fun hy ↦
    hΦ _ (lt_of_le_of_ne (fun k hk ↦ y.2 ⟨k, hk⟩) (Ne.symm hy))
  have hfix (t : I) (y : fixedPoints K.1 (OnePoint V)) (hy : (y : OnePoint V) ∈ withTypesIn A Φ) :
      E (⟨y, hy⟩, t) ∈ fixedPoints K.1 Y := fun l ↦
    (hEG l ⟨y, hy⟩ t).symm.trans (congrArg (fun z ↦ E (z, t)) (Subtype.ext (y.2 l)))
  let h' : I × fixedPoints K.1 (OnePoint V) → fixedPoints K.1 Y := fun p ↦
    if hp : (p.2 : OnePoint V) ∈ withTypesIn A Φ then ⟨_, hfix p.1 p.2 hp⟩ else f₀.fixed K.1 p.2
  have hv (t : I) (y : fixedPoints K.1 (OnePoint V)) (hy : (y : OnePoint V) ∈ withTypesIn A Φ) :
      (h' (t, y) : Y) = E (⟨y, hy⟩, t) := congrArg Subtype.val (dite_eq_left hy)
  refine P.degree_modEq_fixedPoints hG hA (fun g y ↦ A.smul_mem g) h𝒮 O K f₀ f₁ h' ?_
    (fun w t y hy ↦ ?_)
    (fun y hy ↦ Subtype.ext ((hv 0 y (hsub y hy)).trans (hE0 _)))
    fun y hy ↦ Subtype.ext ((hv 1 y (hsub y hy)).trans (hE1 _))
  · rw [IsInducing.subtypeVal.continuousOn_iff, continuousOn_iff_continuous_domRestrict]
    have h1 : (univ ×ˢ fixedSphereSingularPart K.1 (A : Set (OnePoint V))).domRestrict
        (Subtype.val ∘ h') =
        fun p ↦ E (⟨p.1.2, hsub _ p.2.2⟩, p.1.1) := funext fun p ↦ hv p.1.1 p.1.2 (hsub _ p.2.2)
    rw [h1]
    fun_prop
  · induction w using QuotientGroup.induction_on with | H n =>
    have h1 := hsub y hy
    refine Subtype.ext ((hv t _ ((withTypesIn A Φ).smul_mem (n : G) h1)).trans ?_)
    exact (hEG n ⟨y, h1⟩ t).trans (congrArg _ (hv t y h1).symm)

/-- **Congruences between degrees.** Let `f₀`, `f₁` be `G`-maps with a `G`-homotopy `h` on `A`. For
the isotropy groups `L` of points outside `A` with type larger than `K`, for which `WL` is finite
and `πₙ(Y^L) ≠ 0`, `n = dim V^L`, suppose `n > 0` and `d(f₀^L) = d(f₁^L)`, and that the points of
`(S^V)^L` in `A` or with larger isotropy group have codimension at least `2`. Then
`d(f₀^K) ≡ d(f₁^K)` modulo `|WK|`. -/
theorem degree_modEq_of_eq (f₀ f₁ : GMap G (OnePoint V) Y) {h : C(A × I, Y)}
    (hh : ∀ (g : G) (a : A) t, h (g • a, t) = g • h (a, t)) (h0 : ∀ a, h (a, 0) = f₀.1 a)
    (h1 : ∀ a, h (a, 1) = f₁.1 a) (K : degreeSupport (OnePoint V) Y (sphereFixedDim G V))
    (hdim : ∀ x ∉ A, OrbitType.mk K.1 < orbitTypeOf G x →
      ∀ hs : stabilizer G x ∈ weylSupport (OnePoint V) Y (sphereFixedDim G V),
        ∃ hp : 0 < sphereFixedDim G V (stabilizer G x),
          HasCodimGap (A : Set (OnePoint V)) 𝒮 (stabilizer G x) 2 ∧
          O.degree f₀ ⟨_, hs, hp⟩ = O.degree f₁ ⟨_, hs, hp⟩) :
    O.degree f₀ K ≡ O.degree f₁ K [ZMOD Nat.card (NormalizerQuotient K.1)] :=
  P.degree_modEq_of_homotopyExtends hG hA h𝒮 O f₀ f₁ K
    (fun _ hL ↦ orbitType_mk_lt_mk_of_lt (isClosed_of_mem_isotropyTypes K.2.1.1.1) hL)
    (P.homotopyExtends hG hA hAG h𝒮 O f₀ f₁ hh h0 h1 (Φ := {τ | OrbitType.mk K.1 < τ})
      (fun _ _ hτ hτ' ↦ lt_of_lt_of_le hτ' hτ) hdim)

/-- **Theorem II(4.11)(ii): realization of degrees.** Let `f : S^V → Y` be a `G`-map, `K` an
isotropy group of `S^V` with `WK` finite, `n = dim V^K > 0` and `πₙ(Y^K) ≠ 0`. Suppose that the
points of `(S^V)^K` in `A` or with larger isotropy group have codimension at least `1`. For each
integer `d ≡ d(f^K)` modulo `|WK|` there is a `G`-map `f'` with `d(f'^K) = d` which agrees with `f`
on `A` and on all points whose isotropy group is not conjugate to a subgroup of `K`. -/
theorem exists_degree_eq (K : degreeSupport (OnePoint V) Y (sphereFixedDim G V))
    (hgap : HasCodimGap (A : Set (OnePoint V)) 𝒮 K.1 1) (f : GMap G (OnePoint V) Y) {d : ℤ}
    (hd : d ≡ O.degree f K [ZMOD Nat.card (NormalizerQuotient K.1)]) :
    ∃ f' : GMap G (OnePoint V) Y, O.degree f' K = d ∧
      ∀ x, (x ∈ A ∨ ¬ orbitTypeOf G x ≤ OrbitType.mk K.1) → f'.1 x = f.1 x := by
  have hKc := isClosed_of_mem_isotropyTypes K.2.1.1.1
  have hM := isGENR_onePoint G V
  let Φ : Set (OrbitType G) := {τ | ¬ τ ≤ OrbitType.mk K.1}
  have hΦ : IsUpperSet Φ := fun τ τ' hτ hτ' h' ↦ hτ' (hτ.trans h')
  have hKΦ : OrbitType.mk K.1 ∉ Φ := fun h ↦ h le_rfl
  have hlt : ∀ τ, OrbitType.mk K.1 < τ → τ ∈ Φ := fun τ hτ ↦ not_le_of_gt hτ
  have hlt' : ∀ L, K.1 < L → OrbitType.mk L ∈ Φ := fun L hL ↦
    hlt _ (orbitType_mk_lt_mk_of_lt hKc hL)
  have h2 := hM.withTypesIn hG hA hAG hΦ
  have h3 := hM.withTypesIn hG hA hAG (isUpperSet_insert_of_lt hΦ hKc hlt)
  obtain ⟨g, hg, hgf, hgd⟩ := P.exists_weylMap hG hA (fun g y ↦ A.smul_mem g) h𝒮 O K hgap f hd
  obtain ⟨F, hFc, hFG, hFf, hFg⟩ := exists_glue_fixedPoints_of_isClosed (T := Unit) h2.1
    (isClosed_fixedPoints_of_subgroup K.1)
    (fun y hy hy' ↦ stabilizer_eq_of_notMem_withTypesIn hlt' hy hy') (fun p ↦ f.1 p.2)
    (by fun_prop) (fun g _ x _ ↦ f.2 g x) (g.comp ContinuousMap.snd) (fun w _ x ↦ hg w x)
    fun _ x hx ↦ (congrArg Subtype.val
      (hgf x ((preimage_withTypesIn_eq (A := A) hKΦ hlt').le hx))).symm
  let B := withTypesIn A (insert (OrbitType.mk K.1) Φ)
  have hB (y : OnePoint V) (hy : y ∈ B) :
      y ∈ withTypesIn A Φ ∨ orbitTypeOf G y = OrbitType.mk K.1 := by
    rcases hy with hy | hy | hy
    exacts [.inl (.inl hy), .inr hy, .inl (.inr hy)]
  obtain ⟨f', hf'G, hf'⟩ := exists_extension_onePoint hG B h3.1 h3.2
    (fun x _ ↦ ⟨(P.connected _ ⟨x, rfl⟩).1, fun y k hk ↦
      (P.connected _ ⟨x, rfl⟩).2 y k (hk.trans_le (Nat.sub_le _ _))⟩)
    ⟨fun x : B ↦ F ((), x), hFc.comp_continuous (f := fun x : B ↦ ((), (x : OnePoint V)))
      (by fun_prop) fun x ↦ ⟨mem_univ _, hB x x.2⟩⟩ fun g x ↦ hFG g () x (hB x x.2)
  refine ⟨⟨f', hf'G⟩, ?_, fun x hx ↦ ?_⟩
  · rw [← hgd]
    refine congrArg (mapDegree _ _) (ContinuousMap.ext fun x ↦ Subtype.ext ?_)
    have hxB : (x : OnePoint V) ∈ B := by
      by_cases hx : (x : OnePoint V) ∈ withTypesIn A Φ
      · exact hx.imp id .inr
      · exact .inr (.inl (congrArg OrbitType.mk (stabilizer_eq_of_notMem_withTypesIn hlt' x.2 hx)))
    exact (hf' ⟨x, hxB⟩).trans (hFg () x)
  · exact (hf' ⟨x, hx.imp id .inr⟩).trans (hFf () x hx)

end Homotopy

/-! ### Free and pointed homotopies -/

include P hG

/-- **Theorem II(4.11)(i) relative to `A`.** Each `G`-map on a closed invariant subspace `A` of
`S^V` which is a `G`-ENR extends to `S^V`. -/
theorem exists_extension {A : SubMulAction G (OnePoint V)} (hA : IsClosed (A : Set (OnePoint V)))
    (hAG : IsGENR G A) (f : C(A, Y)) (hf : ∀ (g : G) a, f (g • a) = g • f a) :
    ∃ F : GMap G (OnePoint V) Y, ∀ a : A, F.1 a = f a := by
  obtain ⟨F, hF, hFf⟩ := exists_extension_onePoint hG A hA hAG
    (fun x _ ↦ ⟨(P.connected _ ⟨x, rfl⟩).1, fun y k hk ↦
      (P.connected _ ⟨x, rfl⟩).2 y k (hk.trans_le (Nat.sub_le _ _))⟩) f hf
  exact ⟨⟨F, hF⟩, hFf⟩

/-- **Theorem II(4.11)(i).** For a fixed point `y₀` of `Y` there is a pointed `G`-map `S^V → Y`. -/
theorem exists_gMap {y₀ : Y} (hy₀ : ∀ g : G, g • y₀ = y₀) :
    ∃ F : GMap G (OnePoint V) Y, F.1 ∞ = y₀ := by
  have hc : IsClosed (inftySubMulAction G V : Set (OnePoint V)) := isClosed_singleton
  obtain ⟨F, hF⟩ := P.exists_extension hG hc (isGENR_inftySubMulAction hG V)
    (.const _ y₀) fun g _ ↦ (hy₀ g).symm
  exact ⟨F, hF ⟨∞, rfl⟩⟩

variable (O : HopfOrientationOn (degreeSupport (OnePoint V) Y (sphereFixedDim G V))
      (OnePoint V) Y (sphereFixedDim G V))

/-- **Theorem II(4.11)(iv) for free homotopies.** For the isotropy groups `K` of `S^V` with `WK`
finite and `πₙ(Y^K) ≠ 0`, `n = dim V^K`, suppose `n > 0`, and that the points of `(S^V)^K` with
larger isotropy group have codimension at least `2` or do not exist. Two `G`-maps `S^V → Y` are
`G`-homotopic if and only if they have the same degrees at all these groups `K`. -/
theorem isGHomotopic_iff
    (hdim : ∀ K ∈ weylSupport (OnePoint V) Y (sphereFixedDim G V),
      0 < sphereFixedDim G V K ∧ HasCodimGap (∅ : Set (OnePoint V)) ∅ K 2)
    (f₀ f₁ : GMap G (OnePoint V) Y) :
    IsGHomotopic G f₀.1 f₁.1 ↔ O.degree f₀ = O.degree f₁ := by
  refine ⟨O.degree_eq_of_isGHomotopic, fun hd ↦ ?_⟩
  have : IsEmpty (⊥ : SubMulAction G (OnePoint V)) := ⟨fun x ↦ x.2⟩
  obtain ⟨F, h1, h2, h3, -⟩ := P.exists_homotopy_extension hG
    (A := (⊥ : SubMulAction G (OnePoint V))) isClosed_empty (.inl this) isSubspaceArrangement_empty
    O f₀ f₁ (h := ⟨fun p ↦ isEmptyElim p.1, continuous_of_const fun p ↦ isEmptyElim p.1⟩)
    (fun _ a ↦ isEmptyElim a) (fun a ↦ isEmptyElim a) (fun a ↦ isEmptyElim a) fun x _ hs ↦
      ⟨(hdim _ hs).1, (hdim _ hs).2, congrFun hd _⟩
  exact ⟨F, h1, h2, h3⟩

/-- **Theorem II(4.11)(iv) for pointed homotopies.** Let `y₀` be a fixed point of `Y`. For the
isotropy groups `K` of `S^V` with `WK` finite and `πₙ(Y^K) ≠ 0`, `n = dim V^K`, suppose `n ≥ 2` and
`dim V^L ≤ dim V^K - 2` for all isotropy groups `L > K` of points of `V`. Two pointed `G`-maps
`S^V → Y` are pointed `G`-homotopic if and only if they have the same degrees at all these groups
`K`. -/
theorem isPointedGHomotopic_iff {y₀ : Y} (hy₀ : ∀ g : G, g • y₀ = y₀)
    (hdim : ∀ K ∈ weylSupport (OnePoint V) Y (sphereFixedDim G V),
      HasCodimGap ({∞} : Set (OnePoint V)) ∅ K 2)
    (f₀ f₁ : GMap G (OnePoint V) Y) (h₀ : f₀.1 ∞ = y₀) (h₁ : f₁.1 ∞ = y₀) :
    IsPointedGHomotopic G ∞ y₀ f₀.1 f₁.1 ↔ O.degree f₀ = O.degree f₁ := by
  refine ⟨fun ⟨F, h1, _, h2, h3⟩ ↦ O.degree_eq_of_isGHomotopic ⟨F, h1, h2, h3⟩, fun hd ↦ ?_⟩
  have hc : IsClosed (inftySubMulAction G V : Set (OnePoint V)) := isClosed_singleton
  obtain ⟨F, h1, h2, h3, h4⟩ := P.exists_homotopy_extension hG hc (isGENR_inftySubMulAction hG V)
    isSubspaceArrangement_infty O f₀ f₁ (h := .const _ y₀) (fun g _ _ ↦ (hy₀ g).symm)
    (fun a ↦ ((congrArg f₀.1 a.2).trans h₀).symm) (fun a ↦ ((congrArg f₁.1 a.2).trans h₁).symm)
    fun x _ hs ↦ by
      have h5 := hdim _ hs
      refine ⟨?_, h5, congrFun hd _⟩
      rcases h5 with h5 | h5
      · exact absurd h5 (nonempty_iff_ne_empty.1 ⟨⟨∞, fun _ ↦ rfl⟩, .inl rfl⟩)
      · exact two_pos.trans_le h5.1
  exact ⟨F, h1, fun t ↦ h4 ⟨∞, rfl⟩ t, h2, h3⟩

end SphereHopfAssumptions

end TopComb
