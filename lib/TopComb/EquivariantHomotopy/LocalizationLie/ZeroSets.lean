module

public import TopComb.EquivariantHomotopy.StableLocalization.LocalizationTheorem
public import TopComb.EquivariantHomotopy.AdmissibleStable.Cofinal
public import TopComb.CompactLie.Stabilizer
import Mathlib.Analysis.Complex.Tietze

/-!
# The set `X^S` and maps with given zeros for topological groups

Let `G` be a topological group, for instance a compact Lie group, and `S` a class of continuous
complex representations which contains `0` and is closed under direct sums and isomorphisms. The set
`X^S` of the localization theorem (`TopComb.localizedSet`) consists of the points whose isotropy
group fixes only the zero vector in the representations of `S`; see T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, p. 194.

* `TopComb.RelGCWComplex.exists_equivariantMap_zeroSet_of_finite_orbitTypes`: let `(X, A)` be a
  relative `G`-complex of finite dimension with finitely many orbit types outside of `A`, such that
  the isotropy group of each point outside of `A` fixes a non-zero vector in a representation of
  `S`. Then there are `V ∈ S` and a `G`-map `X → V` with zero set `A`.
* `TopComb.notMem_localizedSet_iff_of_compactSpace`: for a compact group the complement of `X^S`
  consists of the orbits which have a `G`-map into `V ∖ {0}` for some `V ∈ S`.
* `TopComb.mem_movableSubgroups_continuousWithoutTrivialSummand`: each proper closed subgroup of a
  compact Lie group fixes a non-zero vector in a continuous representation without trivial summand.
  Hence `X^S = X^G` for the class `S` of these representations
  (`TopComb.localizedSet_continuousWithoutTrivialSummand`).

For a finite group the finiteness assumption holds, and the statements are those of
`TopComb.EquivariantHomotopy.StableLocalization.VanishingMaps`.
-/

@[expose] public section

noncomputable section

open Set Topology TauCeti

universe u v

namespace TopComb

/-! ### Extension over cells -/

section Cells

variable {G : Type v} [Group G] [TopologicalSpace G] {X : Type u}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The group acts continuously on a direct sum of copies of a continuous representation. -/
theorem ComplexRep.continuousSMul_copies (V : ComplexRep G) [ContinuousSMul G V] (n : ℕ) :
    ContinuousSMul G (V.copies n) := by
  rw [← AdmissibleReps.mem_continuous_iff, AdmissibleReps.mem_iff_mk_mem, ComplexRep.mk_copies]
  exact AddSubmonoid.nsmul_mem _
    (AdmissibleReps.mem_iff_mk_mem.1 (AdmissibleReps.mem_continuous_iff.2 inferInstance)) n

/-- **Extension over cells without new zeros.** Let `B` be obtained from `A` by attaching cells
whose isotropy groups fix a non-zero vector of `W`, and let `u : A → V` be a `G`-map with zero set
`D`. Then there is a `G`-map `B → V ⊕ W` with zero set `D`. -/
theorem GCellAttachment.exists_extend_zeroSet_of_continuousSMul {A B D : Set X} {n : ℕ}
    (c : GCellAttachment.{u, v, u} G A B n) (hA : IsClosed A) (hDA : D ⊆ A) (V W : ComplexRep G)
    [ContinuousSMul G V] [ContinuousSMul G W]
    (hW : ∀ j, ∃ w : W, w ≠ 0 ∧ ∀ g ∈ c.isotropy j, g • w = w) (u : X → V)
    (hu : ContinuousOn u A) (huG : ∀ (g : G), ∀ x ∈ A, u (g • x) = g • u x)
    (hu0 : ∀ x ∈ A, u x = 0 ↔ x ∈ D) :
    ∃ u' : X → V.prod W, ContinuousOn u' B ∧ (∀ (g : G), ∀ x ∈ B, u' (g • x) = g • u' x) ∧
      ∀ x ∈ B, u' x = 0 ↔ x ∈ D := by
  choose w hw0 hwG using hW
  -- the extension of `u` over the cells
  have hex : ∀ j, ∃ k : C(CubeDisk n, repFixed V (c.isotropy j)),
      ∀ x : CubeDisk n, ‖(x : Fin n → ℝ)‖ = 1 → (k x : V) = u (c.charMap j x) := by
    intro j
    have hs : IsClosed {x : CubeDisk n | ‖(x : Fin n → ℝ)‖ = 1} :=
      isClosed_eq continuous_subtype_val.norm continuous_const
    let f : C({x : CubeDisk n | ‖(x : Fin n → ℝ)‖ = 1}, repFixed V (c.isotropy j)) :=
      ⟨fun x ↦ ⟨u (c.charMap j x), fun g hg ↦ by
          rw [← huG g _ (c.charMap_mem_base j x x.2), c.smul_charMap j g hg]⟩,
        (hu.comp_continuous ((c.charMap j).continuous.comp continuous_subtype_val)
          fun x ↦ c.charMap_mem_base j x x.2).subtype_mk _⟩
    have : TietzeExtension (repFixed V (c.isotropy j)) := TietzeExtension.of_tvs ℝ
    obtain ⟨k, hk⟩ := f.exists_restrict_eq hs
    exact ⟨k, fun x hx ↦ congrArg Subtype.val (DFunLike.congr_fun hk ⟨x, hx⟩)⟩
  choose k hk using hex
  let a : Unit × X → V.prod W := fun p ↦ ((u p.2, 0) : V × W)
  let κ : c.ι → C(Unit × CubeDisk n, V.prod W) := fun j ↦
    ⟨fun p ↦ (((k j p.2 : V), ((1 - ‖(p.2 : Fin n → ℝ)‖ : ℝ) : ℂ) • w j) : V × W),
      ((continuous_subtype_val.comp ((k j).continuous.comp continuous_snd)).prodMk
        ((Complex.continuous_ofReal.comp (continuous_const.sub
          (continuous_subtype_val.comp continuous_snd).norm)).smul continuous_const))⟩
  have : ContinuousSMul G (V.prod W) := inferInstanceAs (ContinuousSMul G (V × W))
  have ha : ContinuousOn a (univ ×ˢ A) :=
    (hu.comp continuous_snd.continuousOn fun p (hp : p ∈ univ ×ˢ A) ↦ hp.2).prodMk
      continuousOn_const
  obtain ⟨F, hF, hFG, hFA, hFc⟩ := c.exists_extend_prod (W := Unit) (Y := V.prod W) hA a ha
    (fun g _ x hx ↦ Prod.ext (huG g x hx) (smul_zero g).symm) κ
    (fun j g hg p ↦ Prod.ext ((k j p.2).2 g hg) (by
      change g • (_ : ℂ) • w j = (_ : ℂ) • w j
      rw [smul_comm, hwG j g hg]))
    fun j _ x hx ↦ Prod.ext (hk j x hx) (by
      change ((1 - ‖(x : Fin n → ℝ)‖ : ℝ) : ℂ) • w j = 0
      rw [hx, sub_self, Complex.ofReal_zero, zero_smul])
  refine ⟨fun x ↦ F ((), x), hF.comp (continuous_const.prodMk continuous_id).continuousOn
    fun x hx ↦ ⟨trivial, hx⟩, fun g x hx ↦ hFG g () x hx, fun x hx ↦ ?_⟩
  change F ((), x) = 0 ↔ x ∈ D
  by_cases hxA : x ∈ A
  · rw [hFA () x hxA, ← hu0 x hxA]
    exact ⟨fun h ↦ congrArg Prod.fst h, fun h ↦ Prod.ext h rfl⟩
  · refine iff_of_false ?_ fun h ↦ hxA (hDA h)
    obtain ⟨j, g, y, hy, rfl⟩ := c.exists_eq x hx hxA
    rw [hFc, smul_eq_zero_iff_eq]
    intro h
    have h1 : ((1 - ‖(y : Fin n → ℝ)‖ : ℝ) : ℂ) • w j = 0 := congrArg Prod.snd h
    rcases smul_eq_zero.1 h1 with h2 | h2
    · rw [Complex.ofReal_eq_zero, sub_eq_zero] at h2
      exact hy.ne h2.symm
    · exact hw0 j h2

namespace RelGCWComplex

variable {C D : Set X}

/-- **Equivariant maps into multiples of a representation.** Let `(C, D)` be a relative `G`-complex
and `V` a representation in which the isotropy group of each cell fixes a non-zero vector. For each
`n` there is a `G`-map from the skeleton `X_{n-1}` to `V ⊕ ⋯ ⊕ V`, `n` summands, with zero set
`D`. -/
theorem exists_map_copies_zeroSet_of_continuousSMul (K : RelGCWComplex G C D) (V : ComplexRep G)
    [ContinuousSMul G V]
    (hV : ∀ n (j : K.cell n), ∃ v : V, v ≠ 0 ∧ ∀ g ∈ K.isotropy n j, g • v = v) (n : ℕ) :
    ∃ u : X → V.copies n, ContinuousOn u (K.skeletonLT n) ∧
      (∀ (g : G), ∀ x ∈ K.skeletonLT n, u (g • x) = g • u x) ∧
      ∀ x ∈ K.skeletonLT n, u x = 0 ↔ x ∈ D := by
  induction n with
  | zero =>
    refine ⟨fun _ ↦ 0, continuousOn_const, fun g _ _ ↦ (smul_zero g).symm, fun x hx ↦ ?_⟩
    rw [K.skeletonLT_zero] at hx
    exact iff_of_true rfl hx
  | succ n ih =>
    obtain ⟨u, hu, huG, hu0⟩ := ih
    have := V.continuousSMul_copies n
    exact (K.cells n).exists_extend_zeroSet_of_continuousSMul (K.isClosed_skeletonLT n)
      (K.base_subset_skeletonLT n)
      _ V (hV n) u hu huG hu0

end RelGCWComplex

end Cells

/-! ### Finitely many orbit types -/

section Family

variable {G : Type v} [Group G] {S : AddSubmonoid (ComplexRepClass G)}

/-- If a subgroup fixes a non-zero vector in a representation of `S`, then so does each subgroup of
it. -/
theorem movableSubgroups_of_le {H K : Subgroup G} (hK : K ∈ movableSubgroups S) (h : H ≤ K) :
    H ∈ movableSubgroups S := by
  obtain ⟨V, hV, v, hv0, hv⟩ := hK
  exact ⟨V, hV, v, hv0, fun g hg ↦ hv g (h hg)⟩

/-- **A common representation for finitely many orbit types.** If the subgroups of the set `𝔉` have
finitely many conjugacy classes and each of them fixes a non-zero vector in a representation of `S`,
then there is one representation of `S` in which each of them fixes a non-zero vector. -/
theorem exists_common_rep_of_finite_orbitTypes {𝔉 : Set (Subgroup G)}
    (hf : (OrbitType.mk '' 𝔉).Finite) (h𝔉 : 𝔉 ⊆ movableSubgroups S) :
    ∃ V : ComplexRep G, ComplexRepClass.mk V ∈ S ∧
      ∀ H ∈ 𝔉, ∃ v : V, v ≠ 0 ∧ ∀ g ∈ H, g • v = v := by
  suffices h : ∃ V : ComplexRep G, ComplexRepClass.mk V ∈ S ∧ ∀ t ∈ OrbitType.mk '' 𝔉,
      ∀ H, OrbitType.mk H = t → ∃ v : V, v ≠ 0 ∧ ∀ g ∈ H, g • v = v by
    obtain ⟨V, hV, h⟩ := h
    exact ⟨V, hV, fun H hH ↦ h _ (mem_image_of_mem _ hH) H rfl⟩
  refine Set.Finite.induction_on_subset (motive := fun T _ ↦ ∃ V : ComplexRep G,
    ComplexRepClass.mk V ∈ S ∧ ∀ t ∈ T, ∀ H, OrbitType.mk H = t →
      ∃ v : V, v ≠ 0 ∧ ∀ g ∈ H, g • v = v) _ hf ?_ ?_
  · exact ⟨.zero G, S.zero_mem, fun t ht ↦ ht.elim⟩
  · rintro _ T ⟨K, hK, rfl⟩ - - ⟨V, hV, h⟩
    obtain ⟨W, hW, w, hw0, hwK⟩ := h𝔉 hK
    refine ⟨V.prod W, S.add_mem hV hW, ?_⟩
    rintro t (rfl | ht) H hH
    · obtain ⟨g, rfl⟩ := orbitType_mk_eq_mk_iff.1 hH.symm
      refine ⟨((0, g • w) : V × W), fun h0 ↦ hw0 ?_, ?_⟩
      · exact (smul_eq_zero_iff_eq g).1 (congrArg Prod.snd h0)
      · rintro _ ⟨k, hk, rfl⟩
        refine Prod.ext (smul_zero _) ?_
        change (g * k * g⁻¹) • g • w = g • w
        rw [smul_smul, inv_mul_cancel_right, mul_smul, hwK k hk]
    · obtain ⟨v, hv0, hvH⟩ := h t ht H hH
      exact ⟨((v, 0) : V × W), fun h0 ↦ hv0 (congrArg Prod.fst h0),
        fun g hg ↦ Prod.ext (hvH g hg) (smul_zero g)⟩

end Family

section Zeros

variable {G : Type v} [Group G] [TopologicalSpace G] {S : AddSubmonoid (ComplexRepClass G)}
  {X : Type u} [TopologicalSpace X] [MulAction G X]

/-- **Equivariant maps with prescribed zero set.** Let `S` be a class of continuous representations
of the topological group `G` and let `(X, A)` be a relative `G`-complex of finite dimension with
finitely many orbit types in `X ∖ A`, such that the isotropy group of each point `x ∉ A` fixes a
non-zero vector in a representation of the class `S`. Then there are `V ∈ S` and a `G`-map `X → V`
with zero set `A`. -/
theorem RelGCWComplex.exists_equivariantMap_zeroSet_of_finite_orbitTypes [ContinuousSMul G X]
    (hSc : S ≤ (AdmissibleReps.continuous G).toAddSubmonoid) {A : Set X}
    (K : RelGCWComplex G (univ : Set X) A) {d : ℕ} (hd : K.skeletonLT d = univ)
    (hfin : (orbitTypeOf G '' Aᶜ).Finite)
    (hA : ∀ x ∉ A, MulAction.stabilizer G x ∈ movableSubgroups S) :
    ∃ V : ComplexRep G, ComplexRepClass.mk V ∈ S ∧
      ∃ u : EquivariantMap G X V, ∀ x, u x = 0 ↔ x ∈ A := by
  obtain ⟨V, hV, h⟩ := exists_common_rep_of_finite_orbitTypes (S := S)
    (𝔉 := MulAction.stabilizer G '' Aᶜ) (by rwa [image_image])
    (by rintro _ ⟨x, hx, rfl⟩; exact hA x hx)
  have := AdmissibleReps.mem_continuous_iff.1 (AdmissibleReps.mem_iff_mk_mem.2 (hSc hV))
  obtain ⟨u, hu, huG, hu0⟩ := K.exists_map_copies_zeroSet_of_continuousSMul V (fun n j ↦ by
    rw [← K.stabilizer_charMap_center n j]
    exact h _ (mem_image_of_mem _ fun h' ↦
      (K.charMap_center_mem n j).2 (K.base_subset_skeletonLT n h'))) d
  rw [hd] at hu huG hu0
  refine ⟨V.copies d, ?_, ⟨⟨u, continuousOn_univ.1 hu⟩, fun g x ↦ huG g x trivial⟩,
    fun x ↦ hu0 x trivial⟩
  rw [ComplexRep.mk_copies]
  exact S.nsmul_mem hV d

/-- **The complement of `X^S`** for a compact group `G` and a Hausdorff `G`-space `X`: the orbits
which can be mapped equivariantly into `V ∖ {0}` for a representation `V` of the class `S` of
continuous representations (T. tom Dieck, *Transformation Groups*, p. 194). -/
theorem notMem_localizedSet_iff_of_compactSpace [ContinuousSMul G X] [CompactSpace G] [T2Space X]
    (hSc : S ≤ (AdmissibleReps.continuous G).toAddSubmonoid) {x : X} :
    x ∉ localizedSet S X ↔ ∃ V : ComplexRep G, ComplexRepClass.mk V ∈ S ∧
      ∃ u : EquivariantMap G (MulAction.orbit G x) V, ∀ y, u y ≠ 0 := by
  rw [localizedSet, mem_ofPred_eq, not_not]
  constructor
  · rintro ⟨V, hV, v, hv0, hv⟩
    refine ⟨V, hV, ?_⟩
    have := AdmissibleReps.mem_continuous_iff.1 (AdmissibleReps.mem_iff_mk_mem.2 (hSc hV))
    have hwd : ∀ g g' : G, g • x = g' • x → g • v = g' • v := fun g g' h ↦ by
      rw [← inv_smul_eq_iff, smul_smul]
      refine hv _ ?_
      rw [MulAction.mem_stabilizer_iff, mul_smul, h, inv_smul_smul]
    let p : G → MulAction.orbit G x := fun g ↦ ⟨g • x, g, rfl⟩
    have hpc : Continuous p := (continuous_id.smul continuous_const).subtype_mk _
    have hps : Function.Surjective p := by
      rintro ⟨_, g, rfl⟩
      exact ⟨g, rfl⟩
    have hp : IsQuotientMap p := hpc.isClosedMap.isQuotientMap hpc hps
    let f : MulAction.orbit G x → V := fun y ↦ y.2.choose • v
    have hf : ∀ (y : MulAction.orbit G x) (g : G), g • x = y → f y = g • v := fun y g h ↦
      hwd _ _ (y.2.choose_spec.trans h.symm)
    have hfc : Continuous f := hp.continuous_iff.2 (by
      rw [show f ∘ p = fun g ↦ g • v from funext fun g ↦ hf _ g rfl]
      exact continuous_id.smul continuous_const)
    refine ⟨⟨⟨f, hfc⟩, fun g y ↦ ?_⟩, fun y h ↦ hv0 ?_⟩
    · obtain ⟨g', hg'⟩ := y.2
      refine (hf (g • y) (g * g') ?_).trans ((mul_smul g g' v).trans ?_)
      · rw [mul_smul]
        exact congrArg (g • ·) hg'
      · exact congrArg (g • ·) (hf y g' hg').symm
    · exact (smul_eq_zero_iff_eq _).1 h
  · rintro ⟨V, hV, u, hu⟩
    refine ⟨V, hV, u ⟨x, MulAction.mem_orbit_self x⟩, hu _, fun g hg ↦ ?_⟩
    rw [← u.map_smul]
    exact congrArg u (Subtype.ext hg)

end Zeros

/-! ### Continuous representations without trivial summand -/

section Lie

variable (G : Type v) [Group G] [TopologicalSpace G]

/-- **The class of the continuous representations without trivial summand.** -/
def continuousWithoutTrivialSummand : AddSubmonoid (ComplexRepClass G) :=
  withoutTrivialSummand G ⊓ (AdmissibleReps.continuous G).toAddSubmonoid

variable {G}

/-- The class of `V` belongs to this class if and only if `V` is continuous and `0` is its only
fixed vector. -/
theorem mk_mem_continuousWithoutTrivialSummand {V : ComplexRep G} :
    ComplexRepClass.mk V ∈ continuousWithoutTrivialSummand G ↔
      (∀ v : V, (∀ g : G, g • v = v) → v = 0) ∧ ContinuousSMul G V :=
  and_congr mk_mem_withoutTrivialSummand AdmissibleReps.mem_continuous_iff

variable [IsTopologicalGroup G] [CompactSpace G]

/-- **Splitting off the trivial summand.** If a subgroup `H` of a compact group fixes a vector `v`
of a continuous representation which is not fixed by the whole group, then `H` fixes a non-zero
vector in a continuous representation without trivial summand. -/
theorem mem_movableSubgroups_of_smul_ne {H : Subgroup G} (V : ComplexRep G) [ContinuousSMul G V]
    (v : V) (hH : ∀ g ∈ H, g • v = v) {g₀ : G} (hg₀ : g₀ • v ≠ v) :
    H ∈ movableSubgroups (continuousWithoutTrivialSummand G) := by
  let B : Subrepresentation (Representation.ofDistribMulAction ℂ G V) :=
    { toSubmodule :=
        { carrier := {x | ∀ g : G, g • x = x}
          zero_mem' := fun g ↦ smul_zero g
          add_mem' := fun {x y} hx hy g ↦ by rw [smul_add, hx, hy]
          smul_mem' := fun c x hx g ↦ by rw [smul_comm, hx] }
      apply_mem_toSubmodule := fun g x hx k ↦ by
        change k • g • x = g • x
        rw [hx g, hx k] }
  let U : ComplexRep G := V.ofSubrepresentation B
  have hU : ∀ (g : G) (u : U), g • u = u := fun g u ↦ Subtype.ext (u.2 g)
  obtain ⟨R, e, he, heU⟩ := ComplexRep.exists_isIsomorphic_prod_of_continuous (U := U) (V := V)
    B.toSubmodule.subtype Subtype.val_injective fun _ _ ↦ rfl
  have hR : ContinuousSMul G R := AdmissibleReps.mem_continuous_iff.1
    (AdmissibleReps.right_mem (U := U) (W := V) ⟨e, he⟩ (AdmissibleReps.mem_continuous_iff.2 ‹_›))
  refine ⟨R, mk_mem_continuousWithoutTrivialSummand.2 ⟨fun r hr ↦ ?_, hR⟩, (e.symm v).2, ?_, ?_⟩
  · let p : U.prod R := ((0, r) : U × R)
    have h1 : ∀ g : G, g • e p = e p := fun g ↦
      (he g p).symm.trans (congrArg e (Prod.ext (hU g 0) (hr g)))
    have h2 : e ((⟨e p, h1⟩, 0) : U × R) = e p := heU _
    exact (congrArg Prod.snd (e.injective h2)).symm
  · intro h0
    refine hg₀ ?_
    have h1 : e (g₀ • e.symm v) = e (e.symm v) := congrArg e
      (Prod.ext (hU g₀ _) ((congrArg (g₀ • ·) h0).trans ((smul_zero g₀).trans h0.symm)))
    rwa [he, e.apply_symm_apply] at h1
  · intro g hg
    have h1 : g • e.symm v = e.symm v := e.injective (by rw [he, e.apply_symm_apply, hH g hg])
    exact congrArg Prod.snd h1

/-- **A closed subgroup of a compact Lie group is the isotropy group of a vector of a continuous
complex representation** (compare G. E. Bredon, *Introduction to Compact Transformation Groups*,
Theorem 0.5.2, for orthogonal representations). -/
theorem exists_complexRep_stabilizer_eq (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    ∃ V : ComplexRep G, ContinuousSMul G V ∧ ∃ v : V, MulAction.stabilizer G v = H := by
  have : T2Space G := hG.1
  obtain ⟨m, ρ, v, hρ, hv⟩ := exists_orthogonalHom_stabilizer_eq hG H hH
  let A : G → Matrix (Fin m) (Fin m) ℂ := fun g ↦
    (ρ g : Matrix (Fin m) (Fin m) ℝ).map Complex.ofReal
  have hA1 : A 1 = 1 := by
    simp only [A, map_one, Submonoid.coe_one]
    exact Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
  have hAm : ∀ g h, A (g * h) = A g * A h := fun g h ↦ by
    simp only [A, map_mul, Submonoid.coe_mul]
    exact Matrix.map_mul (f := Complex.ofRealHom)
  let _ : DistribMulAction G (Fin m → ℂ) :=
    { smul := fun g x ↦ (A g).mulVec x
      one_smul := fun x ↦ (congrArg (Matrix.mulVec · x) hA1).trans (Matrix.one_mulVec x)
      mul_smul := fun g h x ↦ (congrArg (Matrix.mulVec · x) (hAm g h)).trans
        (Matrix.mulVec_mulVec x _ _).symm
      smul_zero := fun g ↦ Matrix.mulVec_zero _
      smul_add := fun g ↦ Matrix.mulVec_add _ }
  have hsm : ∀ (g : G) (x : Fin m → ℂ), g • x = (A g).mulVec x := fun _ _ ↦ rfl
  let _ : SMulCommClass G ℂ (Fin m → ℂ) := ⟨fun g c x ↦ Matrix.mulVec_smul _ c x⟩
  refine ⟨⟨Fin m → ℂ⟩, ⟨?_⟩, fun i ↦ (v i : ℂ), ?_⟩
  · have hAc : Continuous A :=
      (continuous_subtype_val.comp hρ).matrix_map Complex.continuous_ofReal
    exact (hAc.comp continuous_fst).matrix_mulVec continuous_snd
  · ext g
    have h1 : g ∈ H ↔ Matrix.toEuclideanLin (ρ g : Matrix (Fin m) (Fin m) ℝ) v = v := by
      rw [← SetLike.mem_coe, ← hv]
      rfl
    rw [h1, MulAction.mem_stabilizer_iff]
    refine funext_iff.trans (Iff.trans (forall_congr' fun i ↦ ?_) (PiLp.ext_iff).symm)
    have h2 : (A g).mulVec (fun i ↦ (v i : ℂ)) i =
        ((Matrix.toEuclideanLin (ρ g : Matrix (Fin m) (Fin m) ℝ) v i : ℝ) : ℂ) := by
      simp [A, Matrix.mulVec, dotProduct, Matrix.toLpLin_apply]
    exact (congrArg (· = (v i : ℂ)) h2).to_iff.trans Complex.ofReal_inj

/-- **Each proper closed subgroup of a compact Lie group fixes a non-zero vector in a continuous
representation without trivial summand.** -/
theorem mem_movableSubgroups_continuousWithoutTrivialSummand
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) :
    H ∈ movableSubgroups (continuousWithoutTrivialSummand G) ↔ H ≠ ⊤ := by
  constructor
  · rintro ⟨V, hV, v, hv0, hv⟩ rfl
    exact hv0 ((mk_mem_continuousWithoutTrivialSummand.1 hV).1 v fun g ↦ hv g trivial)
  · intro h
    obtain ⟨V, hV, v, hv⟩ := exists_complexRep_stabilizer_eq hG hH
    obtain ⟨g₀, hg₀⟩ : ∃ g, g ∉ H := by
      by_contra h'
      push Not at h'
      exact h ((Subgroup.eq_top_iff' H).2 h')
    rw [← hv] at hg₀ ⊢
    exact mem_movableSubgroups_of_smul_ne V v (fun g hg ↦ hg) hg₀

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- No continuous representation without trivial summand has a non-zero vector fixed by `G`. -/
theorem top_notMem_movableSubgroups_continuousWithoutTrivialSummand :
    ⊤ ∉ movableSubgroups (continuousWithoutTrivialSummand G) := by
  rintro ⟨V, hV, v, hv0, hv⟩
  exact hv0 ((mk_mem_continuousWithoutTrivialSummand.1 hV).1 v fun g ↦ hv g trivial)

/-- **`X^S = X^G` for the class of the continuous representations without trivial summand** of a
compact Lie group (T. tom Dieck, *Transformation Groups*, p. 194). -/
theorem localizedSet_continuousWithoutTrivialSummand
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {X : Type u} [TopologicalSpace X] [T1Space X]
    [MulAction G X] [ContinuousSMul G X] :
    localizedSet (continuousWithoutTrivialSummand G) X = MulAction.fixedPoints G X := by
  ext x
  have hcl : IsClosed (MulAction.stabilizer G x : Set G) :=
    isClosed_singleton.preimage (continuous_id.smul continuous_const : Continuous fun g : G ↦ g • x)
  rw [localizedSet, mem_ofPred_eq, mem_movableSubgroups_continuousWithoutTrivialSummand hG hcl,
    not_not, Subgroup.eq_top_iff', MulAction.mem_fixedPoints]
  rfl

/-- For the class of the continuous representations without trivial summand of a compact Lie group
the pointed subspace `X^S` is the fixed point set `X^G`. -/
theorem PointedGSpace.coe_localizedSub_continuousWithoutTrivialSummand
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (X : PointedGSpace.{u} G) [T1Space X]
    [ContinuousSMul G X] :
    (localizedSub (continuousWithoutTrivialSummand G) X : Set X) = MulAction.fixedPoints G X := by
  rw [coe_localizedSub top_notMem_movableSubgroups_continuousWithoutTrivialSummand,
    localizedSet_continuousWithoutTrivialSummand hG]

end Lie

end TopComb
