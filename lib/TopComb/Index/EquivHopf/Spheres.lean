module

public import TopComb.Index.EquivHopf.Perturb
public import TopComb.Index.EquivHopf.Cylinder
public import TopComb.Index.EquivHopf.Orbits
public import TopComb.Index.SphereDegree
public import TopComb.Index.BallSphereDegree
public import TauCeti.AlgebraicTopology.FundamentalGroup.Product
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section

/-!
# The theorem of Kushkuley and Balanov for products of spheres

Let a finite group `G` act on `(S^m)^k`, `m ≥ 2`, through linear isometries of `(ℝ^{m+1})^k` that
commute with the factorwise normalization, and on the unit sphere `S(V)` of a real inner product
space `V` of dimension `km + 1` through linear isometries (`TopComb.EquivHopf.SphAct`). If
`φ, ψ : (S^m)^k → S(V)` are joined by an equivariant vector-valued homotopy that avoids zero
at every point with nontrivial stabilizer, then `|G|` divides `deg φ − deg ψ`, for every pair
of orientations (`TopComb.EquivHopf.card_dvd_degree_sub_of_homotopy`). In particular this holds
when the endpoints are nonantipodal at those points (`TopComb.EquivHopf.card_dvd_degree_sub`).

This is the theorem of Kushkuley and Balanov (Theorem 5.3 of arXiv:1502.02975; Z. Balanov,
A. Kushkuley, *Geometric methods in degree theory for equivariant maps*, LNM 1632, Cor. 2.4) for
`M = (S^m)^k` and linear actions, with the equivariant homotopy on the singular set given by the
normalized straight-line homotopy, which is the form in which the proof of Corollary 5.4 of
arXiv:1502.02975 uses it.

The local degree of the homotopy on `(S^m)^k × (0, 1)` is `±(deg ψ − deg φ)`
(`TopComb.EquivHopf.localDegree_cylinder_eq`). Its zeros form a compact set of free points.
An equivariant regular approximation
(`TopComb.EquivHopf.SphAct.exists_regular_approx`) has the same local degree and finitely many
zeros, all free, so its local degree is divisible by `|G|`
(`TopComb.EquivHopf.card_dvd_localDegree`).
-/

noncomputable section

open Set Metric Function Topology Module Filter TauCeti TauCeti.HomologicalOrientation
open scoped ContDiff

namespace TopComb.EquivHopf

variable {k m : ℕ}

/-! ### `(S^m)^k` inside `W` -/

/-- The inclusion `(S^m)^k → W`. -/
def toAmb (x : Fin k → Examples.Sphere m) : Amb k m :=
  fun i => (x i : EuclideanSpace ℝ (Fin (m + 1)))

theorem continuous_toAmb : Continuous (toAmb (k := k) (m := m)) := by
  unfold toAmb; fun_prop

theorem toAmb_mem_sph (x : Fin k → Examples.Sphere m) : toAmb x ∈ Sph k m := fun i => by
  simp [toAmb]

theorem toAmb_injective : Injective (toAmb (k := k) (m := m)) := fun _ _ h =>
  funext fun i => Subtype.ext (congrFun h i)

/-- The point of `(S^m)^k` of a point of `Sph`. -/
def ofSph (w : Amb k m) (hw : w ∈ Sph k m) : Fin k → Examples.Sphere m :=
  fun i => ⟨w i, by simpa using hw i⟩

theorem toAmb_ofSph (w : Amb k m) (hw : w ∈ Sph k m) : toAmb (ofSph w hw) = w := rfl

theorem range_toAmb : range (toAmb (k := k) (m := m)) = Sph k m :=
  Subset.antisymm (range_subset_iff.2 toAmb_mem_sph) fun w hw => ⟨ofSph w hw, rfl⟩

namespace SphAct

variable {G : Type*} [Group G] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (A : SphAct G k m V)

/-- The action of `G` on `(S^m)^k`. -/
def actM (g : G) (x : Fin k → Examples.Sphere m) : Fin k → Examples.Sphere m :=
  ofSph (A.act g (toAmb x)) (A.act_mem_sph g (toAmb_mem_sph x))

theorem toAmb_actM (g : G) (x : Fin k → Examples.Sphere m) :
    toAmb (A.actM g x) = A.act g (toAmb x) := rfl

theorem actM_mul (g h : G) (x : Fin k → Examples.Sphere m) :
    A.actM (g * h) x = A.actM g (A.actM h x) := by
  apply toAmb_injective
  rw [toAmb_actM, toAmb_actM, toAmb_actM, map_mul]; rfl

theorem actM_one (x : Fin k → Examples.Sphere m) : A.actM 1 x = x := by
  apply toAmb_injective
  rw [toAmb_actM, map_one]; rfl

theorem continuous_actM (g : G) : Continuous (A.actM g) := by
  have : Continuous fun x => A.act g (toAmb x) := (A.act g).continuous.comp continuous_toAmb
  refine continuous_pi fun i => Continuous.subtype_mk ((continuous_apply i).comp this) _

/-- The action on `(S^m)^k × (0, 1)`, as permutations. -/
def actP : G →* Equiv.Perm ((Fin k → Examples.Sphere m) × ioo) where
  toFun g :=
    { toFun := fun p => (A.actM g p.1, p.2)
      invFun := fun p => (A.actM g⁻¹ p.1, p.2)
      left_inv := fun p => by simp [← actM_mul, actM_one]
      right_inv := fun p => by simp [← actM_mul, actM_one] }
  map_one' := by ext p <;> simp [actM_one]
  map_mul' g h := by ext p <;> simp [actM_mul]

end SphAct

/-! ### The theorem -/

variable {G : Type*} [Group G] [Fintype G] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- **The theorem of Kushkuley and Balanov for products of spheres.** An equivariant
vector-valued homotopy between unit-valued maps, nonzero on points with nontrivial stabilizer,
gives a congruence of their degrees modulo the order of the group. -/
theorem card_dvd_degree_sub_of_homotopy (A : SphAct G k m V) (hm : 2 ≤ m) {n : ℕ}
    (hn : k * m = n + 1) [Fact (finrank ℝ V = n + 1 + 1)]
    (o : HomologicalOrientation (Fin k → Examples.Sphere m) (Fin k → EuclideanSpace ℝ (Fin m))
      (n + 1))
    (hE : finrank ℝ (Fin k → EuclideanSpace ℝ (Fin m)) = n + 1)
    (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (n + 1))) (n + 1))
    (φ ψ : C(Fin k → Examples.Sphere m, sphere (0 : V) 1))
    (K : C(ℝ × (Fin k → Examples.Sphere m), V))
    (h₀ : ∀ x, K (0, x) = (φ x : V)) (h₁ : ∀ x, K (1, x) = (ψ x : V))
    (hK : ∀ g t x, K (t, A.actM g x) = A.rep g (K (t, x)))
    (hN : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (∃ g ≠ (1 : G), A.actM g x = x) → K (t, x) ≠ 0) :
    (Fintype.card G : ℤ) ∣ o.degree oS hE φ - o.degree oS hE ψ := by
  classical
  set M := Fin k → Examples.Sphere m
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  -- Extend the homotopy to the ambient space and average it over the group.
  have hemb : IsClosedEmbedding (toAmb (k := k) (m := m)) :=
    continuous_toAmb.isClosedEmbedding toAmb_injective
  have hembY : IsClosedEmbedding (Prod.map (toAmb (k := k) (m := m)) (id : ℝ → ℝ)) :=
    hemb.prodMap IsClosedEmbedding.id
  obtain ⟨F₀, hF₀⟩ := ContinuousMap.exists_extension hembY
    (K.comp ⟨Prod.swap, continuous_swap⟩)
  have hF₀x : ∀ (x : M) (t : ℝ), F₀ (toAmb x, t) = K (t, x) :=
    fun x t => congrArg (fun f => f (x, t)) hF₀
  set F : AmbY k m → V := fun y =>
    (Fintype.card G : ℝ)⁻¹ • ∑ g, A.rep g⁻¹ (F₀ (A.actY g y))
  have hFe : A.Equi F := A.equi_avg F₀
  have hF : Continuous F := continuous_const.smul (continuous_finsetSum _ fun g _ =>
    (A.rep g⁻¹).continuous.comp (F₀.continuous.comp (A.continuous_actY g)))
  have hFx : ∀ (x : M) (t : ℝ), F (toAmb x, t) = K (t, x) := by
    intro x t
    have : ∀ g : G, A.rep g⁻¹ (F₀ (A.actY g (toAmb x, t))) = K (t, x) := by
      intro g
      have h : A.actY g (toAmb x, t) = (toAmb (A.actM g x), t) := rfl
      rw [h, hF₀x, hK, A.rep_inv_apply_apply]
    simp only [F, this, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hcard.ne', one_smul]
  -- The free points in the interior form an open set containing all cylinder zeros.
  have hSphc : IsCompact (Sph k m) := range_toAmb (k := k) (m := m) ▸
    isCompact_range continuous_toAmb
  set Z' : Set (AmbY k m) := Sph k m ×ˢ Icc (0 : ℝ) 1
  have hZ' : IsCompact Z' := hSphc.prod isCompact_Icc
  set Fr : Set (AmbY k m) := {y | ∀ g : G, A.actY g y = y → g = 1}
  have hFr : IsOpen Fr := by
    have : Fr = ⋂ g : G, {y | A.actY g y = y → g = 1} := by ext; simp [Fr]
    rw [this]
    refine isOpen_iInter_of_finite fun g => ?_
    by_cases hg : g = 1
    · simp [hg]
    · have : {y : AmbY k m | A.actY g y = y → g = 1} = {y | A.actY g y ≠ y} := by
        ext y; simp [hg]
      rw [this]
      exact isOpen_ne_fun (A.continuous_actY g) continuous_id
  set Good := Fr ∩ Prod.snd ⁻¹' Ioo (0 : ℝ) 1
  have hGood : IsOpen Good := hFr.inter (isOpen_Ioo.preimage continuous_snd)
  have hzero : ∀ y ∈ Z', F y = 0 → y ∈ Good := by
    rintro y ⟨hy, ht⟩ h0
    let x := ofSph y.1 hy
    have hyx : y = (toAmb x, y.2) := by rw [toAmb_ofSph]
    rw [hyx, hFx] at h0
    have hleft : y.2 ≠ 0 := by
      intro h
      rw [h, h₀] at h0
      have hnorm := norm_eq_of_mem_sphere (φ x)
      rw [h0, norm_zero] at hnorm
      norm_num at hnorm
    have hright : y.2 ≠ 1 := by
      intro h
      rw [h, h₁] at h0
      have hnorm := norm_eq_of_mem_sphere (ψ x)
      rw [h0, norm_zero] at hnorm
      norm_num at hnorm
    refine ⟨fun g hg => ?_, lt_of_le_of_ne ht.1 hleft.symm, lt_of_le_of_ne ht.2 hright⟩
    by_contra hg1
    have hx : A.actM g x = x := toAmb_injective (by
      rw [A.toAmb_actM, toAmb_ofSph]; exact congrArg Prod.fst hg)
    exact hN y.2 ht x ⟨g, hg1, hx⟩ h0
  -- A compact set of free interior points containing all small values on the cylinder.
  set Bad := Z' ∩ Goodᶜ
  have hBad : IsCompact Bad := hZ'.inter_right hGood.isClosed_compl
  obtain ⟨μ, hμ, hμB⟩ : ∃ μ > 0, ∀ y ∈ Bad, μ ≤ ‖F y‖ := by
    rcases Bad.eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, one_pos, by simp [h0]⟩
    · obtain ⟨q, hq, hqmin⟩ := hBad.exists_isMinOn hne (continuous_norm.comp hF).continuousOn
      refine ⟨‖F q‖, norm_pos_iff.2 fun h0 => hq.2 (hzero q hq.1 h0), fun y hy => hqmin hy⟩
  set ν := μ / 2
  have hν : 0 < ν := by positivity
  have hνμ : ν < μ := by simp only [ν]; linarith
  set C := {y ∈ Z' | ‖F y‖ ≤ ν}
  have hC : IsCompact C :=
    hZ'.of_isClosed_subset (hZ'.isClosed.inter (isClosed_le (continuous_norm.comp hF)
      continuous_const)) fun y hy => hy.1
  have hCS : ∀ y ∈ C, y.1 ∈ Sph k m := fun y hy => hy.1.1
  have hCgood : C ⊆ Good := by
    intro y hy
    by_contra hy'
    have := hμB y ⟨hy.1, hy'⟩
    linarith [hy.2]
  have hCfree : ∀ y ∈ C, ∀ g, A.actY g y = y → g = 1 := fun y hy => (hCgood hy).1
  have hinC : ∀ y ∈ Z', ‖F y‖ < ν → y ∈ C := fun y hy hFy => ⟨hy, hFy.le⟩
  -- An equivariant regular approximation `H`.
  have hV : finrank ℝ V = k * m + 1 := by rw [Fact.out (p := finrank ℝ V = n + 1 + 1), hn]
  obtain ⟨H, hH, hHe, hHF, hHreg⟩ := A.exists_regular_approx hV hF hFe hC hCS hCfree hν
  -- Its zeros on `Z` lie in `C` and form a finite set.
  have hHC : ∀ y ∈ Z', H y = 0 → y ∈ C := by
    intro y hy h0
    refine hinC y hy ?_
    have := hHF y
    rwa [h0, zero_sub, norm_neg] at this
  set ZH := {y ∈ C | H y = 0}
  have hZH : ZH.Finite := by
    have hZHc : IsCompact ZH :=
      hC.of_isClosed_subset (hC.isClosed.inter (isClosed_singleton.preimage hH.continuous))
        fun y hy => hy.1
    refine hZHc.finite (isDiscrete_iff_nhdsNE.2 fun y hy => ?_)
    have hev := eventually_ne_of_isRegZ hH (hCS y hy.1) (hHreg y hy.1 hy.2)
    rw [hy.2] at hev
    rw [Filter.inf_principal_eq_bot]
    exact hev.mono fun z hz hzZ => hz (hCS z hzZ.1) hzZ.2
  -- The open cylinder `P = M × (0, 1)`, an oriented connected manifold.
  set ιZ : M × ioo → AmbY k m := fun p => (toAmb p.1, (p.2 : ℝ))
  have hιZ : Continuous ιZ := (continuous_toAmb.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)
  have hιZind : IsInducing ιZ :=
    hemb.isInducing.prodMap (IsInducing.subtypeVal (t := (ioo : Set ℝ)))
  have hιZinj : Injective ιZ := fun p q h => Prod.ext (toAmb_injective (congrArg Prod.fst h))
    (Subtype.ext (congrArg Prod.snd h))
  have hιZS : ∀ p, ιZ p ∈ Z' := fun p =>
    ⟨toAmb_mem_sph p.1, Ioo_subset_Icc_self p.2.2⟩
  have hιZact : ∀ g p, ιZ (A.actP g p) = A.actY g (ιZ p) := fun _ _ => rfl
  have : SimplyConnectedSpace (Examples.Sphere m) :=
    SphereDegree.simplyConnectedSpace_examplesSphere hm
  have : SimplyConnectedSpace M := SphereDegree.simplyConnectedSpace_pi
  have : ContractibleSpace ioo :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace (nonempty_Ioo.2 one_pos)
  have : SimplyConnectedSpace (M × ioo) := inferInstance
  have hP : finrank ℝ ((Fin k → EuclideanSpace ℝ (Fin m)) × ℝ) = n + 1 + 1 := by
    rw [Module.finrank_prod, hE, Module.finrank_self]
  obtain ⟨oP⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := M × ioo) hP
  have hVf : finrank ℝ V = n + 1 + 1 := Fact.out
  obtain ⟨oV⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := V) (E := V) hVf
  -- The difference of the degrees is the local degree of the cylinder map.
  let closedCyl : C(M × unitInterval, V) :=
    K.comp ⟨fun p => ((p.2 : ℝ), p.1), by fun_prop⟩
  let openCyl := closedCyl.comp ⟨cylι M, continuous_cylι M⟩
  obtain ⟨ε, hε, hεeq⟩ := localDegree_cylinder_eq o hE oP hP oV oS
  have hcyl : ∀ p, openCyl p = F (ιZ p) := fun p => (hFx p.1 p.2).symm
  -- The perturbed map on `P`.
  set F₁ : C(M × ioo, V) := ⟨fun p => H (ιZ p), hH.continuous.comp hιZ⟩
  have hF₁ : ∀ p, F₁ p = H (ιZ p) := fun _ => rfl
  -- The straight-line homotopy from the cylinder map to `F₁` has compact fibre over `0`.
  let Hs : openCyl.Homotopy F₁ :=
    { toFun := fun q => (1 - (q.1 : ℝ)) • F (ιZ q.2) + (q.1 : ℝ) • H (ιZ q.2)
      continuous_toFun := by
        have h1 : Continuous fun q : unitInterval × (M × ioo) => F (ιZ q.2) :=
          hF.comp (hιZ.comp continuous_snd)
        have h2 : Continuous fun q : unitInterval × (M × ioo) => H (ιZ q.2) :=
          hH.continuous.comp (hιZ.comp continuous_snd)
        exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul h1).add
          ((continuous_subtype_val.comp continuous_fst).smul h2)
      map_zero_left := fun p => by simp [hcyl]
      map_one_left := fun p => by simp [hF₁] }
  have hpre : IsCompact (ιZ ⁻¹' C) := by
    refine hιZind.isCompact_preimage' hC fun y hy => ?_
    exact ⟨(ofSph y.1 (hCS y hy), ⟨y.2, (hCgood hy).2⟩), rfl⟩
  have hHs : IsCompact (Hs ⁻¹' {0}) := by
    refine (isCompact_univ.prod hpre).of_isClosed_subset
      (isClosed_singleton.preimage Hs.continuous) fun q hq => ⟨mem_univ _, ?_⟩
    have h0 : (1 - (q.1 : ℝ)) • F (ιZ q.2) + (q.1 : ℝ) • H (ιZ q.2) = 0 := hq
    refine hinC _ (hιZS q.2) ?_
    have h1 : F (ιZ q.2) = (q.1 : ℝ) • (F (ιZ q.2) - H (ιZ q.2)) := by
      rw [smul_sub]
      linear_combination (norm := module) h0
    rw [h1, norm_smul, Real.norm_of_nonneg q.1.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) q.1.2.2).trans_lt (by
      rw [norm_sub_rev]; exact hHF _)
  have hL := oP.localDegree_eq_of_homotopy_of_isCompact oV hP hVf Hs hHs
  -- `|G|` divides the local degree of `F₁`.
  have hF₁e : ∀ g p, F₁ (A.actP g p) = A.rep g (F₁ p) := fun g p => by
    rw [hF₁, hF₁, hιZact, hHe]
  have hfin : (F₁ ⁻¹' {0}).Finite := by
    refine (hZH.preimage hιZinj.injOn).subset fun p hp => ?_
    have h0 : H (ιZ p) = 0 := hp
    exact ⟨hHC _ (hιZS p) h0, h0⟩
  have hfree : ∀ p, F₁ p = 0 → ∀ g, A.actP g p = p → g = 1 := by
    intro p hp g hg
    exact hCfree _ (hHC _ (hιZS p) hp) g (by rw [← hιZact, hg])
  have hτ : ∀ g, Continuous (A.actP g) := fun g =>
    ((A.continuous_actM g).comp continuous_fst).prodMk continuous_snd
  have hdvd := card_dvd_localDegree oP oV hP hVf A.actP hτ (fun g => A.rep g) F₁ hF₁e hfin hfree
  rw [← hL, hεeq φ ψ closedCyl h₀ h₁] at hdvd
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have : o.degree oS hE φ - o.degree oS hE ψ =
      (-ε) * (ε * (o.degree oS hE ψ - o.degree oS hE φ)) := by
    rw [← mul_assoc, neg_mul, hεε]; ring
  rw [this]
  exact dvd_mul_of_dvd_right hdvd _

/-- **The theorem of Kushkuley and Balanov for `(S^m)^k`** (Theorem 5.3 of arXiv:1502.02975, for
products of spheres with linear actions). Let `G` act on `(S^m)^k`, `m ≥ 2`, and on `S(V)`,
`dim V = km + 1 = n + 2`, as in `SphAct`, and let `φ, ψ : (S^m)^k → S(V)` be equivariant with
`φ(x) ≠ −ψ(x)` at every point with nontrivial stabilizer (where the normalized straight-line
homotopy is an equivariant homotopy). Then `deg φ ≡ deg ψ mod |G|` for all orientations. -/
theorem card_dvd_degree_sub (A : SphAct G k m V) (hm : 2 ≤ m) {n : ℕ} (hn : k * m = n + 1)
    [Fact (finrank ℝ V = n + 1 + 1)]
    (o : HomologicalOrientation (Fin k → Examples.Sphere m) (Fin k → EuclideanSpace ℝ (Fin m))
      (n + 1))
    (hE : finrank ℝ (Fin k → EuclideanSpace ℝ (Fin m)) = n + 1)
    (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (n + 1))) (n + 1))
    (φ ψ : C(Fin k → Examples.Sphere m, sphere (0 : V) 1))
    (hφ : ∀ g x, (φ (A.actM g x) : V) = A.rep g (φ x))
    (hψ : ∀ g x, (ψ (A.actM g x) : V) = A.rep g (ψ x))
    (hN : ∀ x, (∃ g ≠ (1 : G), A.actM g x = x) → (φ x : V) ≠ -(ψ x : V)) :
    (Fintype.card G : ℤ) ∣ o.degree oS hE φ - o.degree oS hE ψ := by
  let K : C(ℝ × (Fin k → Examples.Sphere m), V) :=
    ⟨fun p => (1 - p.1) • (φ p.2 : V) + p.1 • (ψ p.2 : V), by fun_prop⟩
  refine card_dvd_degree_sub_of_homotopy A hm hn o hE oS φ ψ K ?_ ?_ ?_ ?_
  · intro x; simp [K]
  · intro x; simp [K]
  · intro g t x; simp [K, hφ, hψ, map_add, map_smul]
  intro t ht x hx h0
  change (1 - t) • (φ x : V) + t • (ψ x : V) = 0 at h0
  apply hN x hx
  have h : (1 - t) • (φ x : V) = -(t • (ψ x : V)) := eq_neg_of_add_eq_zero_left h0
  have h2 := congrArg norm h
  rw [norm_neg, norm_smul, norm_smul, norm_eq_of_mem_sphere (φ x), norm_eq_of_mem_sphere (ψ x),
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1] at h2
  have ht2 : t = 1 / 2 := by linarith
  rw [ht2, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  have : (1 / 2 : ℝ) • ((φ x : V) + (ψ x : V)) = 0 := by
    rw [smul_add, h, neg_add_cancel]
  rw [smul_eq_zero] at this
  rcases this with h | h
  · norm_num at h
  · exact eq_neg_of_add_eq_zero_left h

end TopComb.EquivHopf
