module

public import TopComb.TransformationGroups.SigmaHomology.DoubleCylinder
public import TopComb.TransformationGroups.SigmaHomology.SphereProducts
public import TauCeti.Topology.Homotopy.HomotopyGroup.Product

/-!
# The homology of `Σ_k^{2n-1}`

Section I.7 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), pp. 51–52. For `n ≥ 2` the space `Σ_k^{2n-1}` is the double mapping cylinder of the maps `p₁`
and `p₁ ∘ φ^k` from `S^{n-1} × S^{n-1}` to `S^{n-1}` (`TopComb.SigmaSpace.cylinder`). The
Mayer–Vietoris sequence and the matrix of `φ^k` in homology give the integral homology groups:

* even `n`: `H_{n-1}(Σ_k^{2n-1}) = ℤ/k` (`TopComb.SigmaSpace.nonempty_addEquiv_zmod`) and
  `H_n(Σ_k^{2n-1}) = 0` for `k ≠ 0` (`TopComb.SigmaSpace.subsingleton_homology_self`);
* odd `n` and even `k`, or `k = 0`: `H_{n-1} = ℤ = H_n`
  (`TopComb.SigmaSpace.nonempty_addEquiv_int`);
* odd `n` and odd `k`: the homology of a sphere
  (`TopComb.SigmaSpace.subsingleton_homology_of_odd`);
* `H_0 = ℤ = H_{2n-1}` (`TopComb.SigmaSpace.nonempty_addEquiv_int_zero`,
  `TopComb.SigmaSpace.nonempty_addEquiv_int_top`), and the other groups vanish
  (`TopComb.SigmaSpace.subsingleton_homology`).

The space `Σ_k^{2n-1}` is `(n-2)`-connected (`TopComb.SigmaSpace.isConnBelow`), in particular simply
connected for `n ≥ 3` (`TopComb.SigmaSpace.simplyConnectedSpace`).
-/

@[expose] public section

noncomputable section

open Set Metric TopologicalSpace unitInterval

namespace TopComb

variable {n : ℕ} {k : ℤ}

/-! ### `Σ_k` as a double mapping cylinder -/

/-- The point `(x, r y)` of `S^{n-1} × Dⁿ`, for `(x, y) ∈ S^{n-1} × S^{n-1}` and `r ∈ [0,1]`. -/
def SigmaTorus.shrink (a : SigmaTorus n) (r : I) : SigmaPiece n :=
  SigmaPiece.mk a.fst ((r : ℝ) • a.snd) a.norm_fst (by
    rw [norm_smul, a.norm_snd, mul_one, Real.norm_of_nonneg r.2.1]
    exact r.2.2)

theorem SigmaTorus.continuous_shrink :
    Continuous fun p : SigmaTorus n × I => p.1.shrink p.2 :=
  SigmaPiece.continuous_mk (SigmaTorus.continuous_fst.comp _root_.continuous_fst)
    ((continuous_subtype_val.comp _root_.continuous_snd).smul
      (SigmaTorus.continuous_snd.comp _root_.continuous_fst)) _ _

theorem SigmaTorus.norm_shrink_snd (a : SigmaTorus n) (r : I) : ‖(a.shrink r).snd‖ = r := by
  change ‖(r : ℝ) • a.snd‖ = r
  rw [norm_smul, a.norm_snd, mul_one, Real.norm_of_nonneg r.2.1]

theorem SigmaTorus.shrink_one (a : SigmaTorus n) : a.shrink 1 = a.val :=
  SigmaPiece.ext rfl (one_smul ℝ a.snd)

theorem SigmaTorus.shrink_injective {a b : SigmaTorus n} {r : I} (hr : r ≠ 0)
    (h : a.shrink r = b.shrink r) : a = b :=
  SigmaTorus.ext (show (a.shrink r).fst = (b.shrink r).fst by rw [h])
    (smul_right_injective _ (fun h' => hr (Subtype.ext h'))
      (congrArg (fun p : SigmaPiece n => p.snd) h))

theorem SigmaTorus.shrink_zero_eq_iff {a b : SigmaTorus n} :
    a.shrink 0 = b.shrink 0 ↔ a.fst = b.fst :=
  ⟨fun h => show (a.shrink 0).fst = (b.shrink 0).fst by rw [h], fun h => SigmaPiece.ext h (by
    change (0 : ℝ) • a.snd = (0 : ℝ) • b.snd
    rw [zero_smul, zero_smul])⟩

theorem SigmaTorus.exists_shrink (p : SigmaPiece n) : ∃ (a : SigmaTorus n) (r : I),
    a.shrink r = p := by
  let r : I := ⟨‖p.snd‖, norm_nonneg _, p.norm_snd_le⟩
  by_cases h : p.snd = 0
  · refine ⟨SigmaTorus.mk p.fst p.fst p.norm_fst p.norm_fst, 0, SigmaPiece.ext rfl ?_⟩
    change (0 : ℝ) • p.fst = p.snd
    rw [zero_smul, h]
  · refine ⟨SigmaTorus.mk p.fst (‖p.snd‖⁻¹ • p.snd) p.norm_fst (norm_smul_inv_norm h), r,
      SigmaPiece.ext rfl ?_⟩
    change ‖p.snd‖ • ‖p.snd‖⁻¹ • p.snd = p.snd
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]

theorem SigmaTorus.shrink_notMem {a : SigmaTorus n} {r : I} (h : (r : ℝ) < 1) :
    a.shrink r ∉ sigmaTorus n := fun h' => by
  have : ‖(a.shrink r).snd‖ = 1 := h'
  rw [a.norm_shrink_snd] at this
  exact h.ne this

instance : CompactSpace (SigmaTorus n) :=
  isCompact_iff_compactSpace.1 (isClosed_sigmaTorus (n := n)).isCompact


namespace SigmaSpace

/-- The radius `min(1, 2s)` in the first copy of `S^{n-1} × Dⁿ`. -/
def radius (s : I) : I :=
  ⟨min 1 (2 * s), le_min zero_le_one (mul_nonneg zero_le_two s.2.1), min_le_left _ _⟩

theorem continuous_radius : Continuous radius := by
  unfold radius
  fun_prop

theorem radius_of_le {s : I} (h : (s : ℝ) ≤ 1 / 2) : (radius s : ℝ) = 2 * s :=
  min_eq_right (by linarith)

theorem radius_of_ge {s : I} (h : 1 / 2 ≤ (s : ℝ)) : radius s = 1 :=
  Subtype.ext (min_eq_left (by linarith))

theorem radius_symm {s : I} (h : 1 / 2 ≤ (s : ℝ)) : (radius (σ s) : ℝ) = 2 - 2 * s := by
  rw [radius_of_le (by rw [unitInterval.coe_symm_eq]; linarith), unitInterval.coe_symm_eq]
  ring

variable (n k) in
/-- The map `(S^{n-1} × S^{n-1}) × [0,1] → Σ_k^{2n-1}` sending `((x, y), s)` to `(x, 2s y)` in the
first copy of `S^{n-1} × Dⁿ` for `s ≤ 1/2`, and to `(x', (2 - 2s) y')` in the second copy for
`s ≥ 1/2`, where `(x', y') = φ^k(x, y)`. -/
def cylinderMap : C(SigmaTorus n × I, SigmaSpace n k) where
  toFun p := if (p.2 : ℝ) ≤ 1 / 2 then inl (p.1.shrink (radius p.2)) else
    inr (((sigmaPhi n ^ k) p.1).shrink (radius (σ p.2)))
  continuous_toFun := by
    refine Continuous.if_le ?_ ?_ (by fun_prop) continuous_const fun p hp => ?_
    · exact continuous_inl.comp (SigmaTorus.continuous_shrink.comp
        (continuous_fst.prodMk (continuous_radius.comp continuous_snd)))
    · exact continuous_inr.comp (SigmaTorus.continuous_shrink.comp
        (((sigmaPhi n ^ k).continuous.comp continuous_fst).prodMk
          (continuous_radius.comp (unitInterval.continuous_symm.comp continuous_snd))))
    · rw [radius_of_ge hp.ge, radius_of_ge (by rw [unitInterval.coe_symm_eq, hp]; norm_num),
        SigmaTorus.shrink_one, SigmaTorus.shrink_one, inl_torus]

theorem cylinderMap_of_le (a : SigmaTorus n) {s : I} (h : (s : ℝ) ≤ 1 / 2) :
    cylinderMap n k (a, s) = inl (a.shrink (radius s)) :=
  ite_eq_left h

theorem cylinderMap_of_ge (a : SigmaTorus n) {s : I} (h : 1 / 2 ≤ (s : ℝ)) :
    cylinderMap n k (a, s) = inr (((sigmaPhi n ^ k) a).shrink (radius (σ s))) := by
  rcases h.lt_or_eq with h | h
  · exact ite_eq_right (not_le.2 h)
  · rw [cylinderMap_of_le a h.ge, radius_of_ge h.le,
      radius_of_ge (by rw [unitInterval.coe_symm_eq, ← h]; norm_num), SigmaTorus.shrink_one,
      SigmaTorus.shrink_one, inl_torus]

variable (n k) in
/-- The height function `|y| / 2` on the first copy, `1 - |y| / 2` on the second copy. -/
def level : C(SigmaSpace n k, ℝ) :=
  desc ⟨fun p => ‖p.snd‖ / 2, (SigmaPiece.continuous_snd.norm).div_const 2⟩
    ⟨fun p => 1 - ‖p.snd‖ / 2, continuous_const.sub ((SigmaPiece.continuous_snd.norm).div_const 2)⟩
    fun a => by
      change ‖a.snd‖ / 2 = 1 - ‖((sigmaPhi n ^ k) a).snd‖ / 2
      rw [SigmaTorus.norm_snd, SigmaTorus.norm_snd]
      norm_num

theorem level_cylinderMap (a : SigmaTorus n) (s : I) :
    level n k (cylinderMap n k (a, s)) = s := by
  rcases le_total (s : ℝ) (1 / 2) with h | h
  · rw [cylinderMap_of_le a h]
    change ‖(a.shrink (radius s)).snd‖ / 2 = s
    rw [SigmaTorus.norm_shrink_snd, radius_of_le h]
    ring
  · rw [cylinderMap_of_ge a h]
    change 1 - ‖(((sigmaPhi n ^ k) a).shrink (radius (σ s))).snd‖ / 2 = s
    rw [SigmaTorus.norm_shrink_snd, radius_symm h]
    ring

variable (n k) in
/-- **`Σ_k^{2n-1}` is the double mapping cylinder** of the maps `(x, y) ↦ x` and
`(x, y) ↦ x'`, `(x', y') = φ^k(x, y)`, from `S^{n-1} × S^{n-1}` to `S^{n-1}`. -/
def cylinder : CylinderPresentation (SigmaTorus.fstMap n)
    ((SigmaTorus.fstMap n).comp (sigmaPhiMap n k)) (SigmaSpace n k) where
  proj := cylinderMap n k
  surjective z := by
    rcases inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · obtain ⟨a, r, rfl⟩ := SigmaTorus.exists_shrink p
      have h : ((⟨r / 2, by have := r.2.1; positivity, by linarith [r.2.2]⟩ : I) : ℝ) ≤ 1 / 2 := by
        change (r : ℝ) / 2 ≤ 1 / 2
        linarith [r.2.2]
      refine ⟨(a, _), (cylinderMap_of_le a h).trans (congrArg (fun r => inl (a.shrink r))
        (Subtype.ext ((radius_of_le h).trans ?_)))⟩
      change 2 * ((r : ℝ) / 2) = r
      ring
    · obtain ⟨a, r, rfl⟩ := SigmaTorus.exists_shrink p
      have h : 1 / 2 ≤ ((⟨1 - r / 2, by linarith [r.2.2], by linarith [r.2.1]⟩ : I) : ℝ) := by
        change 1 / 2 ≤ 1 - (r : ℝ) / 2
        linarith [r.2.2]
      refine ⟨((sigmaPhi n ^ k).symm a, _), (cylinderMap_of_ge _ h).trans ?_⟩
      rw [Homeomorph.apply_symm_apply]
      refine congrArg (fun r => inr (a.shrink r)) (Subtype.ext ((radius_symm h).trans ?_))
      change 2 - 2 * (1 - (r : ℝ) / 2) = r
      ring
  surjective_left x := ⟨SigmaTorus.mk x x x.norm_coe x.norm_coe, rfl⟩
  surjective_right x := by
    refine ⟨(sigmaPhi n ^ k).symm (SigmaTorus.mk x x x.norm_coe x.norm_coe), ?_⟩
    change SigmaTorus.fstMap n ((sigmaPhi n ^ k) ((sigmaPhi n ^ k).symm _)) = x
    rw [Homeomorph.apply_symm_apply]
    rfl
  zero_iff a b := by
    have h : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
    have h' : radius 0 = 0 := Subtype.ext ((radius_of_le h).trans (mul_zero _))
    rw [cylinderMap_of_le a h, cylinderMap_of_le b h, h',
      inl_eq_inl_iff (SigmaTorus.shrink_notMem (by norm_num)), SigmaTorus.shrink_zero_eq_iff]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  one_iff a b := by
    have h : 1 / 2 ≤ ((1 : I) : ℝ) := by norm_num
    have h' : radius (σ 1) = 0 := Subtype.ext ((radius_symm h).trans (by norm_num))
    rw [cylinderMap_of_ge a h, cylinderMap_of_ge b h, h', inr_injective.eq_iff,
      SigmaTorus.shrink_zero_eq_iff]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  snd_eq a b s t h := Subtype.ext (by
    rw [← level_cylinderMap (k := k) a s, h, level_cylinderMap])
  fst_eq a b s h₀ h₁ h := by
    rcases le_or_gt (1 / 2) (s : ℝ) with hs | hs
    · rw [cylinderMap_of_ge a hs, cylinderMap_of_ge b hs] at h
      refine (sigmaPhi n ^ k).injective (SigmaTorus.shrink_injective (fun h' => h₁ ?_)
        (inr_injective h))
      have := (radius_symm hs).symm.trans (congrArg Subtype.val h')
      refine Subtype.ext ?_
      change (s : ℝ) = 1
      have h₀ : ((0 : I) : ℝ) = 0 := rfl
      linarith
    · have hr := radius_of_le hs.le
      rw [cylinderMap_of_le a hs.le, cylinderMap_of_le b hs.le,
        inl_eq_inl_iff (SigmaTorus.shrink_notMem (by linarith))] at h
      refine SigmaTorus.shrink_injective (fun h' => h₀ (Subtype.ext ?_)) h
      have := hr.symm.trans (congrArg Subtype.val h')
      change (s : ℝ) = 0
      have h₀ : ((0 : I) : ℝ) = 0 := rfl
      linarith

/-! ### Path connectivity and simple connectivity -/

/-- `Σ_k^{2n-1}` is path connected, `n ≥ 2`. -/
theorem pathConnectedSpace (hn : 2 ≤ n) (k : ℤ) : PathConnectedSpace (SigmaSpace n k) := by
  have h : IsConnBelow 1 (UnitSph n) := (UnitSph.isConnBelow (by omega)).mono (by omega)
  have hT := SigmaTorus.pathConnectedSpace hn
  exact ((isConnBelow_one_iff _).1 ((cylinder n k).isConnBelow h h
    ((isConnBelow_zero _).2 inferInstance))).2

/-- **`Σ_k^{2n-1}` is `(n-2)`-connected**, `n ≥ 2`. -/
theorem isConnBelow (hn : 2 ≤ n) (k : ℤ) : IsConnBelow (n - 1) (SigmaSpace n k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h : IsConnBelow (m + 1) (UnitSph (m + 2)) := UnitSph.isConnBelow (by omega)
  refine (cylinder (m + 2) k).isConnBelow h h ((IsConnBelow.homotopyEquiv_iff
    (SigmaTorus.prodHomeomorph (m + 2)).toHomotopyEquiv _).2
      ⟨⟨(h.1.some, h.1.some)⟩, fun p i hi => ?_⟩)
  have := h.2 p.1 i (by omega)
  have := h.2 p.2 i (by omega)
  exact (HomotopyGroup.prodEquiv (N := Fin i) p.1 p.2).subsingleton

/-- **`Σ_k^{2n-1}` is simply connected** for `n ≥ 3` (Bredon, *Introduction to Compact
Transformation Groups*, Section I.7, p. 52). -/
theorem simplyConnectedSpace (hn : 3 ≤ n) (k : ℤ) : SimplyConnectedSpace (SigmaSpace n k) :=
  isConnBelow_two_iff_simplyConnectedSpace.1 ((isConnBelow (by omega) k).mono (by omega))

/-! ### The homology groups -/

open IntegralHomology

/-- An abelian group generated by one element whose multiple by `y` vanishes if and only if `b`
divides `y` is `ℤ/b`. -/
theorem _root_.AddMonoidHom.nonempty_addEquiv_zmod {A : Type*} [AddCommGroup A] (f : ℤ →+ A)
    (hf : Function.Surjective f) {b : ℤ} (hb : ∀ y, f y = 0 ↔ b ∣ y) :
    Nonempty (A ≃+ ZMod b.natAbs) := by
  have hk : f.ker = AddSubgroup.zmultiples b := by
    ext y
    rw [AddMonoidHom.mem_ker, hb, Int.mem_zmultiples_iff]
  exact ⟨((QuotientAddGroup.quotientKerEquivOfSurjective f hf).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq hk)).trans (Int.quotientZMultiplesEquivZMod b)⟩

/-- The coefficient `b` in `p₁_* φ^k_* z = a p₁_* z + b p₂_* z`. -/
def coeff (n : ℕ) (k : ℤ) : ℤ := if Even n then -k else if Even k then 0 else 1

theorem exists_push_right (hn : 2 ≤ n) (k : ℤ) : ∃ a : ℤ,
    ∀ z : IntegralHomology (n - 1) (SigmaTorus n),
      push (n - 1) ((SigmaTorus.fstMap n).comp (sigmaPhiMap n k)) z =
        a • push (n - 1) (SigmaTorus.fstMap n) z +
          coeff n k • push (n - 1) (SigmaTorus.sndMap n) z := by
  unfold coeff
  rcases Nat.even_or_odd n with he | ho
  · refine ⟨1 + k, fun z => ?_⟩
    rw [push_comp, (push_sigmaPhi_zpow_of_even hn he k z).1, ite_eq_left he, neg_smul,
      sub_eq_add_neg]
  · rw [ite_eq_right (Nat.not_even_iff_odd.2 ho)]
    rcases Int.even_or_odd k with hk | hk
    · refine ⟨1, fun z => ?_⟩
      rw [push_comp, (push_sigmaPhi_zpow_of_odd hn ho k z).1 hk, ite_eq_left hk, zero_smul,
        add_zero, one_smul]
    · refine ⟨0, fun z => ?_⟩
      rw [push_comp, ((push_sigmaPhi_zpow_of_odd hn ho k z).2 hk).1,
        ite_eq_right (Int.not_even_iff_odd.2 hk), zero_smul, zero_add, one_smul]

/-- `H_{n-1}(Σ_k^{2n-1}) = ℤ/b`. -/
theorem nonempty_addEquiv_zmod_coeff (hn : 2 ≤ n) (k : ℤ) :
    Nonempty (IntegralHomology (n - 1) (SigmaSpace n k) ≃+ ZMod (coeff n k).natAbs) := by
  obtain ⟨a, ha⟩ := exists_push_right hn k
  obtain ⟨e⟩ := UnitSph.nonempty_addEquiv_int hn
  let u : UnitSph n := (UnitSph.isConnBelow (n := n) (by omega)).1.some
  let P := cylinder n k
  refine ((push (n - 1) P.end₁).comp (e.symm : ℤ →+ _)).nonempty_addEquiv_zmod ?_ ?_
  · refine Function.Surjective.comp (g := push (n - 1) P.end₁) ?_ e.symm.surjective
    intro z
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    obtain ⟨δ, hδ₁, hδ₂⟩ := P.exists_connecting m
    have hz : δ z = 0 := by
      have h := ((hδ₁ (δ z)).1 ⟨z, rfl⟩).1
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have := SigmaTorus.pathConnectedSpace (n := 0 + 2) le_rfl
        have := UnitSph.pathConnectedSpace (n := 0 + 2) le_rfl
        exact (bijective_push_zero (SigmaTorus.fstMap (0 + 2))).1 (h.trans (map_zero _).symm)
      · have := SigmaTorus.subsingleton_homology (n := m + 2) (by omega) (q := m) (by omega)
          (by omega) (by omega)
        exact Subsingleton.elim _ _
    obtain ⟨x, y, rfl⟩ := (hδ₂ z).1 hz
    refine ⟨push (m + 1) ((SigmaTorus.fstMap (m + 2)).comp (sigmaPhiMap (m + 2) k))
      (push (m + 1) (SigmaTorus.inlSphere u) x) + y, ?_⟩
    rw [map_add]
    exact congrArg (· + _) ((P.push_end₀_eq_push_end₁_iff (m + 1) x _).2
      ⟨_, SigmaTorus.map_fstMap_inlSphere u x, rfl⟩).symm
  · intro y
    have h := P.push_end₀_eq_push_end₁_iff (n - 1) 0 (e.symm y)
    rw [map_zero, eq_comm] at h
    refine h.trans ⟨?_, ?_⟩
    · rintro ⟨z, h₁, h₂⟩
      rw [ha, h₁, smul_zero, zero_add] at h₂
      refine ⟨e (push (n - 1) (SigmaTorus.sndMap n) z), ?_⟩
      rw [← e.apply_symm_apply y, ← h₂, map_zsmul, smul_eq_mul]
    · rintro ⟨c, rfl⟩
      refine ⟨push (n - 1) (SigmaTorus.inrSphere u) (e.symm c),
        SigmaTorus.map_fstMap_inrSphere hn u _, ?_⟩
      rw [ha, SigmaTorus.map_fstMap_inrSphere hn, SigmaTorus.map_sndMap_inrSphere, smul_zero,
        zero_add, ← map_zsmul, smul_eq_mul]

theorem exists_injective_connecting (hn : 2 ≤ n) (k : ℤ) {q : ℕ} (hq : q ≠ n - 2) :
    ∃ δ : IntegralHomology (q + 1) (SigmaSpace n k) →+ IntegralHomology q (SigmaTorus n),
      Function.Injective δ ∧ ∀ a, (∃ z, δ z = a) ↔ push q (SigmaTorus.fstMap n) a = 0 ∧
        push q ((SigmaTorus.fstMap n).comp (sigmaPhiMap n k)) a = 0 := by
  obtain ⟨δ, hδ₁, hδ₂⟩ := (cylinder n k).exists_connecting q
  refine ⟨δ, (injective_iff_map_eq_zero δ).2 fun z hz => ?_, hδ₁⟩
  have := UnitSph.subsingleton_homology hn (q := q + 1) (by omega) (by omega)
  obtain ⟨x, y, rfl⟩ := (hδ₂ z).1 hz
  rw [Subsingleton.elim x 0, Subsingleton.elim y 0, map_zero, map_zero, add_zero]

/-- `H_n(Σ_k^{2n-1}) = 0` for `b ≠ 0`. -/
theorem subsingleton_homology_of_coeff_ne (hn : 2 ≤ n) (hk : coeff n k ≠ 0) :
    Subsingleton (IntegralHomology n (SigmaSpace n k)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨a, ha⟩ := exists_push_right hn k
  obtain ⟨e⟩ := UnitSph.nonempty_addEquiv_int hn
  obtain ⟨δ, hδ, hδ₁⟩ := exists_injective_connecting hn k (q := m) (by omega)
  refine ⟨fun z w => hδ ?_⟩
  suffices h : ∀ z, δ z = 0 from (h z).trans (h w).symm
  intro z
  obtain ⟨h₁, h₂⟩ := (hδ₁ (δ z)).1 ⟨z, rfl⟩
  refine SigmaTorus.homology_ext hn (h₁.trans (map_zero _).symm) (Eq.trans ?_ (map_zero _).symm)
  have h₃ := (ha (δ z)).symm.trans h₂
  have h₁' : push (m + 1 - 1) (SigmaTorus.fstMap (m + 1)) (δ z) = 0 := h₁
  rw [h₁', smul_zero, zero_add] at h₃
  refine e.injective ((mul_eq_zero.1 ?_).resolve_left hk |>.trans (map_zero e).symm)
  rw [← smul_eq_mul, ← map_zsmul, h₃, map_zero]

/-- `H_n(Σ_k^{2n-1}) = ℤ` for `b = 0`. -/
theorem nonempty_addEquiv_int_of_coeff_eq (hn : 2 ≤ n) (hk : coeff n k = 0) :
    Nonempty (IntegralHomology n (SigmaSpace n k) ≃+ ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨a, ha⟩ := exists_push_right hn k
  obtain ⟨e⟩ := UnitSph.nonempty_addEquiv_int hn
  obtain ⟨δ, hδ, hδ₁⟩ := exists_injective_connecting hn k (q := m) (by omega)
  let u : UnitSph (m + 1) := (UnitSph.isConnBelow (n := m + 1) (by omega)).1.some
  refine ⟨(AddEquiv.ofBijective ((push m (SigmaTorus.sndMap (m + 1))).comp δ) ⟨?_, ?_⟩).trans e⟩
  · refine (injective_iff_map_eq_zero _).2 fun z hz => hδ ?_
    rw [map_zero]
    exact SigmaTorus.homology_ext hn (((hδ₁ (δ z)).1 ⟨z, rfl⟩).1.trans (map_zero _).symm)
      (Eq.trans hz (map_zero _).symm)
  · intro y
    have h₁ : push m (SigmaTorus.fstMap (m + 1)) (push m (SigmaTorus.inrSphere u) y) = 0 :=
      SigmaTorus.map_fstMap_inrSphere hn u y
    obtain ⟨z, hz⟩ := (hδ₁ (push m (SigmaTorus.inrSphere u) y)).2 ⟨h₁, (ha _).trans (by
      rw [hk, zero_smul, add_zero]
      exact (congrArg (a • ·) h₁).trans (smul_zero a))⟩
    exact ⟨z, (congrArg _ hz).trans (SigmaTorus.map_sndMap_inrSphere u y)⟩

/-- **`H_{2n-1}(Σ_k^{2n-1}) = ℤ`**, `n ≥ 2`. -/
theorem nonempty_addEquiv_int_top (hn : 2 ≤ n) (k : ℤ) :
    Nonempty (IntegralHomology (2 * n - 1) (SigmaSpace n k) ≃+ ℤ) := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * n - 1 = m + 1 := ⟨2 * n - 2, by omega⟩
  obtain rfl : m = 2 * n - 2 := by omega
  rw [hm]
  obtain ⟨δ, hδ, hδ₁⟩ := exists_injective_connecting hn k (q := 2 * n - 2) (by omega)
  have := UnitSph.subsingleton_homology hn (q := 2 * n - 2) (by omega) (by omega)
  obtain ⟨e⟩ := SigmaTorus.nonempty_addEquiv_int hn
  exact ⟨(AddEquiv.ofBijective δ ⟨hδ, fun a =>
    (hδ₁ a).2 ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩).trans e⟩

/-- **`H_q(Σ_k^{2n-1}) = 0`** for `q ≠ 0, n - 1, n, 2n - 1`, `n ≥ 2`. -/
theorem subsingleton_homology (hn : 2 ≤ n) (k : ℤ) {q : ℕ} (h₀ : q ≠ 0) (h₁ : q ≠ n - 1)
    (h₂ : q ≠ n) (h₃ : q ≠ 2 * n - 1) : Subsingleton (IntegralHomology q (SigmaSpace n k)) := by
  obtain ⟨q, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  obtain ⟨δ, hδ, hδ₁⟩ := exists_injective_connecting hn k (q := q) (by omega)
  refine ⟨fun z w => hδ ?_⟩
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have := SigmaTorus.pathConnectedSpace hn
    have := UnitSph.pathConnectedSpace hn
    exact (bijective_push_zero (SigmaTorus.fstMap n)).1
      (((hδ₁ (δ z)).1 ⟨z, rfl⟩).1.trans ((hδ₁ (δ w)).1 ⟨w, rfl⟩).1.symm)
  · have := SigmaTorus.subsingleton_homology hn (q := q) (by omega) (by omega) (by omega)
    exact Subsingleton.elim _ _

/-- **`H_0(Σ_k^{2n-1}) = ℤ`**, `n ≥ 2`. -/
theorem nonempty_addEquiv_int_zero (hn : 2 ≤ n) (k : ℤ) :
    Nonempty (IntegralHomology 0 (SigmaSpace n k) ≃+ ℤ) :=
  have := pathConnectedSpace hn k
  nonempty_addEquiv_zero _

/-- **`H_{n-1}(Σ_k^{2n-1}) = ℤ/k`** for even `n` (Bredon, *Introduction to Compact Transformation
Groups*, Section I.7, p. 52); this group is `ℤ` for `k = 0`. -/
theorem nonempty_addEquiv_zmod (hn : 2 ≤ n) (he : Even n) (k : ℤ) :
    Nonempty (IntegralHomology (n - 1) (SigmaSpace n k) ≃+ ZMod k.natAbs) := by
  have h := nonempty_addEquiv_zmod_coeff hn k
  rwa [coeff, ite_eq_left he, Int.natAbs_neg] at h

/-- **`H_n(Σ_k^{2n-1}) = 0`** for even `n` and `k ≠ 0`. -/
theorem subsingleton_homology_self (hn : 2 ≤ n) (he : Even n) (hk : k ≠ 0) :
    Subsingleton (IntegralHomology n (SigmaSpace n k)) :=
  subsingleton_homology_of_coeff_ne hn (by rwa [coeff, ite_eq_left he, neg_ne_zero])

/-- `H_{n-1}(Σ_k^{2n-1}) = ℤ = H_n(Σ_k^{2n-1})` for odd `n` and even `k`, and for `k = 0`. -/
theorem nonempty_addEquiv_int (hn : 2 ≤ n) (h : k = 0 ∨ Odd n ∧ Even k) :
    Nonempty (IntegralHomology (n - 1) (SigmaSpace n k) ≃+ ℤ) ∧
      Nonempty (IntegralHomology n (SigmaSpace n k) ≃+ ℤ) := by
  have hc : coeff n k = 0 := by
    unfold coeff
    rcases h with rfl | ⟨hn, hk⟩
    · rw [neg_zero, ite_eq_left Even.zero, ite_self]
    · rw [ite_eq_right (Nat.not_even_iff_odd.2 hn), ite_eq_left hk]
  have h' := nonempty_addEquiv_zmod_coeff hn k
  rw [hc] at h'
  exact ⟨h', nonempty_addEquiv_int_of_coeff_eq hn hc⟩

/-- **`Σ_k^{2n-1}` has the homology of a sphere** for odd `n ≥ 3` and odd `k`:
`H_q(Σ_k^{2n-1}) = 0` for `q ≠ 0, 2n - 1` (Bredon, *Introduction to Compact Transformation Groups*,
Section I.7, p. 52). -/
theorem subsingleton_homology_of_odd (hn : 2 ≤ n) (ho : Odd n) (hk : Odd k) {q : ℕ} (h₀ : q ≠ 0)
    (h₁ : q ≠ 2 * n - 1) : Subsingleton (IntegralHomology q (SigmaSpace n k)) := by
  have hc : coeff n k = 1 := by
    rw [coeff, ite_eq_right (Nat.not_even_iff_odd.2 ho), ite_eq_right (Int.not_even_iff_odd.2 hk)]
  by_cases h₂ : q = n - 1
  · obtain ⟨e⟩ := nonempty_addEquiv_zmod_coeff hn k
    rw [hc] at e
    subst h₂
    have : Subsingleton (ZMod (Int.natAbs 1)) := inferInstanceAs (Subsingleton (ZMod 1))
    exact e.toEquiv.subsingleton
  by_cases h₃ : q = n
  · subst h₃
    exact subsingleton_homology_of_coeff_ne hn (by rw [hc]; exact one_ne_zero)
  exact subsingleton_homology hn k h₀ h₂ h₃ h₁

end SigmaSpace

end TopComb
