module

public import TopComb.KTheory.DiscBundle
public import TopComb.KTheory.Excision

@[expose] public section

/-!
# Clutching over the sphere bundle of a line bundle

Atiyah, *K-Theory*, §2.2 and §2.6; Atiyah–Bott, *On the periodicity theorem for complex vector
bundles* (1964), §2. Let `V` be a complex line bundle over a compact Hausdorff space `X`, given by
a continuous family `P` of rank-one projections (`TopComb.KTheory.Proj.IsLine`). Its disc and
sphere bundles `D(V) ⊇ S(V)` consist of the pairs `(x, v)` with `v` in the line `P x` and
`‖v‖ ≤ 1`, resp. `‖v‖ = 1`. A difference element on `(D(V), S(V))` whose two bundles are pulled
back from `X` is determined by its *clutching function*, a family of isomorphisms over `S(V)`
(Atiyah's description of `K(D(V), S(V))` by clutching functions on `S(V)`).

* `TopComb.KTheory.Proj.sphVec`: the unit vector of a point of `S(V)`; two points over the same
  base point differ by a phase (`Proj.exists_phase`), and `S(V) → X` is surjective;
* `TopComb.KTheory.Proj.radial`: the map `[0, 1] × S(V) → D(V)`, `(t, (x, v)) ↦ (x, t v)`, a
  quotient map, along which functions constant on `{0} × S(V)_x` descend
  (`Proj.exists_radial_lift`);
* `TopComb.KTheory.SIso`: two projection families on `X` and a family of partial isometries
  between them over `S(V)`, with its class `SIso.cls` in `K(D(V), S(V))`;
* `SIso.cls_eq_of_homotopy`: homotopic clutching functions give equal classes;
* `SIso.cls_eq_zero_of_const`: clutching functions that do not depend on the point of the fibre
  give the class zero;
* `SIso.cls_eq_of_iso`, `SIso.cls_sum`: invariance under partial isometries over `X` and
  additivity under block sums;
* `SIso.cls_comp`: the class of a composite `p → q → r` is the sum of the classes (a rotation
  homotopy from `(V U) ⊕ 1` to `[[0, V], [-U, 0]]`).
-/

noncomputable section

namespace TopComb.KTheory

open Matrix Set
open scoped WithLp

variable {X : Type} [TopologicalSpace X] {N : ℕ}

namespace Proj

/-- `P` is the projection family of a complex line bundle: each `P x` is the projection onto the
line spanned by a unit vector. -/
def IsLine (P : Proj X N) : Prop := ∀ x, ∃ w : Fin N → ℂ, w ⬝ᵥ star w = 1 ∧ P x = rankOne w

variable {P : Proj X N}

/-- The unit vector of a point of the sphere bundle. -/
abbrev sphVec (s : P.sphereBundle) : Fin N → ℂ := WithLp.ofLp s.1.2

theorem sphVec_dotProduct (s : P.sphereBundle) : sphVec s ⬝ᵥ star (sphVec s) = 1 := by
  rw [← EuclideanSpace.inner_eq_star_dotProduct]
  exact inner_self_eq_one_of_norm_eq_one s.2.2

theorem mulVec_sphVec (s : P.sphereBundle) : P s.1.1 *ᵥ sphVec s = sphVec s := s.2.1

theorem continuous_sphVec : Continuous (sphVec (P := P)) :=
  (PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp continuous_subtype_val)

theorem rankOne_sphVec (hP : P.IsLine) (s : P.sphereBundle) : rankOne (sphVec s) = P s.1.1 := by
  obtain ⟨w, hw, hPw⟩ := hP s.1.1
  have hv := mulVec_sphVec s
  rw [hPw, rankOne_mulVec] at hv
  set c := star w ⬝ᵥ sphVec s
  have hc : c * star c = 1 := by
    have h1 := sphVec_dotProduct s
    rw [← hv, star_smul, smul_dotProduct, dotProduct_smul, hw] at h1
    simpa [smul_eq_mul, mul_comm] using h1
  rw [hPw, ← hv, rankOne_smul c hc]

theorem sphVec_mul_star (hP : P.IsLine) (s : P.sphereBundle) (i j : Fin N) :
    sphVec s i * star (sphVec s j) = P s.1.1 i j := by
  rw [← rankOne_sphVec hP s, rankOne_apply]

theorem exists_sphere_mk (hP : P.IsLine) (x : X) : ∃ s : P.sphereBundle, s.1.1 = x := by
  obtain ⟨w, hw, hPw⟩ := hP x
  refine ⟨⟨(x, WithLp.toLp 2 w), ?_, norm_toLp_eq_one hw⟩, rfl⟩
  change P x *ᵥ w = w
  rw [hPw, rankOne_mulVec_self hw]

/-- Two points of the sphere bundle over the same base point differ by a phase. -/
theorem exists_phase (hP : P.IsLine) {s s' : P.sphereBundle} (h : s.1.1 = s'.1.1) :
    ∃ c : ℂ, c * star c = 1 ∧ sphVec s' = c • sphVec s := by
  have hv := mulVec_sphVec s'
  rw [← h, ← rankOne_sphVec hP s, rankOne_mulVec] at hv
  set c := star (sphVec s) ⬝ᵥ sphVec s'
  refine ⟨c, ?_, hv.symm⟩
  have h1 := sphVec_dotProduct s'
  rw [← hv, star_smul, smul_dotProduct, dotProduct_smul, sphVec_dotProduct s] at h1
  simpa [smul_eq_mul, mul_comm] using h1

theorem sphereProj_surjective (hP : P.IsLine) : Function.Surjective P.sphereProj := fun x => by
  obtain ⟨s, hs⟩ := exists_sphere_mk hP x
  exact ⟨s, hs⟩

theorem isQuotientMap_sphereProj [CompactSpace X] [T2Space X] (hP : P.IsLine) :
    Topology.IsQuotientMap P.sphereProj :=
  P.sphereProj.continuous.isClosedMap.isQuotientMap P.sphereProj.continuous
    (sphereProj_surjective hP)

/-- A continuous function on the sphere bundle that is constant on the fibres descends to a
continuous function on the base. -/
theorem exists_sphere_descend [CompactSpace X] [T2Space X] (hP : P.IsLine) {Z : Type*}
    [TopologicalSpace Z] (F : C(P.sphereBundle, Z))
    (hF : ∀ s s' : P.sphereBundle, s.1.1 = s'.1.1 → F s = F s') :
    ∃ G : C(X, Z), ∀ s, G s.1.1 = F s := by
  have hfac : Function.FactorsThrough F P.sphereProj := fun _ _ h => hF _ _ h
  exact ⟨(isQuotientMap_sphereProj hP).lift F hfac, fun s =>
    DFunLike.congr_fun ((isQuotientMap_sphereProj hP).lift_comp F hfac) s⟩

/-- The radial map `[0, 1] × S(V) → D(V)`, `(t, (x, v)) ↦ (x, t v)`. -/
def radial (P : Proj X N) : C(unitInterval × P.sphereBundle, P.discBundle) :=
  ⟨fun q => ⟨(q.2.1.1, (q.1 : ℝ) • q.2.1.2),
    P.smul_mem_discBundle (P.sphereBundle_subset_discBundle q.2.2) q.1.2.1 q.1.2.2⟩, by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))⟩

@[simp]
theorem radial_apply_fst (q : unitInterval × P.sphereBundle) : (P.radial q).1.1 = q.2.1.1 := rfl

theorem radial_one (s : P.sphereBundle) : (P.radial (1, s) : X × _) = s.1 := by
  simp [radial]

theorem radial_surjective (hP : P.IsLine) : Function.Surjective P.radial := by
  rintro ⟨⟨x, w⟩, hw⟩
  by_cases h0 : w = 0
  · obtain ⟨s, hs⟩ := exists_sphere_mk hP x
    refine ⟨(0, s), Subtype.ext ?_⟩
    simp [radial, hs, h0]
  · have hn : 0 < ‖w‖ := norm_pos_iff.2 h0
    refine ⟨(⟨‖w‖, norm_nonneg _, hw.2⟩, ⟨(x, ‖w‖⁻¹ • w), ?_, ?_⟩), Subtype.ext ?_⟩
    · change P x *ᵥ WithLp.ofLp (‖w‖⁻¹ • w) = WithLp.ofLp (‖w‖⁻¹ • w)
      rw [WithLp.ofLp_smul, ← smul_one_smul ℂ ‖w‖⁻¹ (WithLp.ofLp w), mulVec_smul, hw.1]
    · change ‖‖w‖⁻¹ • w‖ = 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    · simp [radial, smul_smul, mul_inv_cancel₀ hn.ne']

theorem isQuotientMap_radial [CompactSpace X] [T2Space X] (hP : P.IsLine) :
    Topology.IsQuotientMap P.radial :=
  P.radial.continuous.isClosedMap.isQuotientMap P.radial.continuous (radial_surjective hP)

/-- A continuous function on `[0, 1] × S(V)` whose restriction to `{0} × S(V)` depends only on
the base point descends to the disc bundle along the radial map. -/
theorem exists_radial_lift [CompactSpace X] [T2Space X] (hP : P.IsLine) {Z : Type*}
    [TopologicalSpace Z] (F : C(unitInterval × P.sphereBundle, Z))
    (hF : ∀ s s' : P.sphereBundle, s.1.1 = s'.1.1 → F (0, s) = F (0, s')) :
    ∃ G : C(P.discBundle, Z), ∀ q, G (P.radial q) = F q := by
  have hfac : Function.FactorsThrough F P.radial := by
    rintro ⟨t, s⟩ ⟨t', s'⟩ h
    have h1 : s.1.1 = s'.1.1 := congrArg (fun d : P.discBundle => d.1.1) h
    have h2 : (t : ℝ) • s.1.2 = (t' : ℝ) • s'.1.2 :=
      congrArg (fun d : P.discBundle => d.1.2) h
    have htt : (t : ℝ) = t' := by
      have := congrArg norm h2
      rwa [norm_smul, norm_smul, s.2.2, s'.2.2, mul_one, mul_one, Real.norm_of_nonneg t.2.1,
        Real.norm_of_nonneg t'.2.1] at this
    have ht : t = t' := Subtype.ext htt
    subst ht
    by_cases h0 : (t : ℝ) = 0
    · have : t = 0 := Subtype.ext h0
      subst this
      exact hF s s' h1
    · have hv : s.1.2 = s'.1.2 := smul_right_injective _ h0 h2
      have : s = s' := Subtype.ext (Prod.ext h1 hv)
      rw [this]
  exact ⟨(isQuotientMap_radial hP).lift F hfac, fun q =>
    DFunLike.congr_fun ((isQuotientMap_radial hP).lift_comp F hfac) q⟩

end Proj

/-! ### Clutching data by partial isometries -/

/-- Clutching data over the sphere bundle: projection families `p`, `q` on `X` and a continuous
family `U` of partial isometries from `p` to `q` over `S(V)`. It defines the difference element
`(p, q, U)` on `(D(V), S(V))`, the bundles being pulled back along `D(V) → X`. -/
structure SIso (P : Proj X N) (ι κ : Type) [Fintype ι] [Fintype κ] where
  /-- The first projection family. -/
  p : C(X, Matrix ι ι ℂ)
  /-- The second projection family. -/
  q : C(X, Matrix κ κ ℂ)
  /-- The clutching function. -/
  U : C(P.sphereBundle, Matrix κ ι ℂ)
  p_mul_self : ∀ x, p x * p x = p x
  p_conjTranspose : ∀ x, (p x)ᴴ = p x
  q_mul_self : ∀ x, q x * q x = q x
  q_conjTranspose : ∀ x, (q x)ᴴ = q x
  U_left : ∀ s, (U s)ᴴ * U s = p s.1.1
  U_right : ∀ s, U s * (U s)ᴴ = q s.1.1

namespace SIso

variable {P : Proj X N} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The difference element on `(D(V), S(V))`. -/
def toTriple (L : SIso P ι κ) : Triple P.discBundle P.discRel ι κ where
  p := fun d => L.p d.1.1
  q := fun d => L.q d.1.1
  v := fun a => L.U (P.discRelToSphere a)
  continuous_p := L.p.continuous.comp P.discProj.continuous
  continuous_q := L.q.continuous.comp P.discProj.continuous
  continuous_v := L.U.continuous.comp P.discRelToSphere.continuous
  p_mul_self _ := L.p_mul_self _
  p_conjTranspose _ := L.p_conjTranspose _
  q_mul_self _ := L.q_mul_self _
  q_conjTranspose _ := L.q_conjTranspose _
  v_left _ := L.U_left _
  v_right _ := L.U_right _

/-- The class of clutching data in `K(D(V), S(V))`. -/
def cls (L : SIso P ι κ) : KRel P.discBundle P.discRel := L.toTriple.cls

theorem U_mul_p (L : SIso P ι κ) (s : P.sphereBundle) : L.U s * L.p s.1.1 = L.U s :=
  mul_eq_of_conjTranspose_mul_self (L.U_left s) (L.p_mul_self _)

theorem q_mul_U (L : SIso P ι κ) (s : P.sphereBundle) : L.q s.1.1 * L.U s = L.U s :=
  mul_eq_of_mul_conjTranspose_self (L.U_right s) (L.q_mul_self _)

variable [CompactSpace X] [T2Space X]

/-- **Homotopy invariance**: clutching data joined by a homotopy of clutching functions (with the
same projection families) have the same class. -/
theorem cls_eq_of_homotopy (hP : P.IsLine) (L₀ L₁ : SIso P ι κ) (hp : ∀ x, L₀.p x = L₁.p x)
    (hq : ∀ x, L₀.q x = L₁.q x) (H : C(unitInterval × P.sphereBundle, Matrix κ ι ℂ))
    (h0 : ∀ s, H (0, s) = L₀.U s) (h1 : ∀ s, H (1, s) = L₁.U s)
    (hH1 : ∀ t s, (H (t, s))ᴴ * H (t, s) = L₀.p s.1.1)
    (hH2 : ∀ t s, H (t, s) * (H (t, s))ᴴ = L₀.q s.1.1) : L₀.cls = L₁.cls := by
  have hqH : ∀ t s, L₀.q s.1.1 * H (t, s) = H (t, s) := fun t s =>
    mul_eq_of_mul_conjTranspose_self (hH2 t s) (L₀.q_mul_self _)
  let F : C(unitInterval × P.sphereBundle, Matrix ι ι ℂ) :=
    ⟨fun q => (H q)ᴴ * H (0, q.2), (H.continuous.matrix_conjTranspose).matrix_mul
      (H.continuous.comp (continuous_const.prodMk continuous_snd))⟩
  obtain ⟨G, hG⟩ := Proj.exists_radial_lift hP F fun s s' h => by
    change (H (0, s))ᴴ * H (0, s) = (H (0, s'))ᴴ * H (0, s')
    rw [hH1, hH1, h]
  have hGF : ∀ d, ∃ q : unitInterval × P.sphereBundle, G d = F q ∧ d.1.1 = q.2.1.1 := fun d => by
    obtain ⟨q, rfl⟩ := Proj.radial_surjective hP d
    exact ⟨q, hG q, rfl⟩
  refine Triple.cls_eq_of_iso ⟨fun d => G d, fun d => L₀.q d.1.1, G.continuous,
    L₀.q.continuous.comp P.discProj.continuous, fun d => ?_, fun d => ?_, fun d => ?_,
    fun d => ?_, fun a => ?_⟩
  · obtain ⟨q, hq', hd⟩ := hGF d
    change (G d)ᴴ * G d = L₀.p d.1.1
    rw [hq', hd]
    obtain ⟨t, s⟩ := q
    change ((H (t, s))ᴴ * H (0, s))ᴴ * ((H (t, s))ᴴ * H (0, s)) = _
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (H (t, s)), hH2, hqH, hH1]
  · obtain ⟨q, hq', hd⟩ := hGF d
    change G d * (G d)ᴴ = L₁.p d.1.1
    rw [hq', hd, ← hp]
    obtain ⟨t, s⟩ := q
    change ((H (t, s))ᴴ * H (0, s)) * ((H (t, s))ᴴ * H (0, s))ᴴ = _
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (H (0, s)), hH2, hqH, hH1]
  · change (L₀.q d.1.1)ᴴ * L₀.q d.1.1 = L₀.q d.1.1
    rw [L₀.q_conjTranspose, L₀.q_mul_self]
  · change L₀.q d.1.1 * (L₀.q d.1.1)ᴴ = L₁.q d.1.1
    rw [L₀.q_conjTranspose, L₀.q_mul_self, hq]
  · change L₁.U (P.discRelToSphere a) * G a.1 = L₀.q a.1.1.1 * L₀.U (P.discRelToSphere a)
    set s := P.discRelToSphere a
    have ha : a.1 = P.radial (1, s) := Subtype.ext (Proj.radial_one s).symm
    rw [ha, hG, ← h1, ← h0]
    change H (1, s) * ((H (1, s))ᴴ * H (0, s)) = L₀.q s.1.1 * H (0, s)
    rw [← Matrix.mul_assoc, hH2]

omit [CompactSpace X] [T2Space X] in
/-- Clutching functions that do not depend on the point of the fibre give the class zero. -/
theorem cls_eq_zero_of_const (hP : P.IsLine) (L : SIso P ι κ) (C : C(X, Matrix κ ι ℂ))
    (hC : ∀ s, L.U s = C s.1.1) : L.cls = 0 := by
  refine Triple.cls_eq_zero_of_isTrivial ⟨fun d => C d.1.1,
    C.continuous.comp P.discProj.continuous, fun d => ?_, fun d => ?_,
    fun a => (hC (P.discRelToSphere a)).symm⟩
  · obtain ⟨s, hs⟩ := Proj.exists_sphere_mk hP d.1.1
    change (C d.1.1)ᴴ * C d.1.1 = L.p d.1.1
    rw [← hs, ← hC, L.U_left]
  · obtain ⟨s, hs⟩ := Proj.exists_sphere_mk hP d.1.1
    change C d.1.1 * (C d.1.1)ᴴ = L.q d.1.1
    rw [← hs, ← hC, L.U_right]

omit [CompactSpace X] [T2Space X] in
/-- Clutching data related by partial isometries over `X` have the same class. -/
theorem cls_eq_of_iso {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (L : SIso P ι κ)
    (L' : SIso P ι' κ') (s : C(X, Matrix ι' ι ℂ)) (t : C(X, Matrix κ' κ ℂ))
    (hs1 : ∀ x, (s x)ᴴ * s x = L.p x) (hs2 : ∀ x, s x * (s x)ᴴ = L'.p x)
    (ht1 : ∀ x, (t x)ᴴ * t x = L.q x) (ht2 : ∀ x, t x * (t x)ᴴ = L'.q x)
    (h : ∀ σ, L'.U σ * s σ.1.1 = t σ.1.1 * L.U σ) : L.cls = L'.cls :=
  Triple.cls_eq_of_iso ⟨fun d => s d.1.1, fun d => t d.1.1, s.continuous.comp
    P.discProj.continuous, t.continuous.comp P.discProj.continuous, fun _ => hs1 _,
    fun _ => hs2 _, fun _ => ht1 _, fun _ => ht2 _, fun a => h (P.discRelToSphere a)⟩

variable {ι' κ' μ : Type} [Fintype ι'] [Fintype κ'] [Fintype μ]

/-- The block sum of clutching data. -/
def sum (L : SIso P ι κ) (M : SIso P ι' κ') : SIso P (ι ⊕ ι') (κ ⊕ κ') where
  p := ⟨fun x => fromBlocks (L.p x) 0 0 (M.p x), Continuous.matrix_fromBlocks L.p.continuous
    continuous_const continuous_const M.p.continuous⟩
  q := ⟨fun x => fromBlocks (L.q x) 0 0 (M.q x), Continuous.matrix_fromBlocks L.q.continuous
    continuous_const continuous_const M.q.continuous⟩
  U := ⟨fun s => fromBlocks (L.U s) 0 0 (M.U s), Continuous.matrix_fromBlocks L.U.continuous
    continuous_const continuous_const M.U.continuous⟩
  p_mul_self x := by
    change fromBlocks _ _ _ _ * fromBlocks _ _ _ _ = fromBlocks _ _ _ _
    rw [fromBlocks_multiply]; simp [L.p_mul_self, M.p_mul_self]
  p_conjTranspose x := by
    change (fromBlocks _ _ _ _)ᴴ = fromBlocks _ _ _ _
    rw [fromBlocks_conjTranspose]; simp [L.p_conjTranspose, M.p_conjTranspose]
  q_mul_self x := by
    change fromBlocks _ _ _ _ * fromBlocks _ _ _ _ = fromBlocks _ _ _ _
    rw [fromBlocks_multiply]; simp [L.q_mul_self, M.q_mul_self]
  q_conjTranspose x := by
    change (fromBlocks _ _ _ _)ᴴ = fromBlocks _ _ _ _
    rw [fromBlocks_conjTranspose]; simp [L.q_conjTranspose, M.q_conjTranspose]
  U_left s := by
    change (fromBlocks _ _ _ _)ᴴ * fromBlocks _ _ _ _ = fromBlocks _ _ _ _
    rw [fromBlocks_conjTranspose, fromBlocks_multiply]; simp [L.U_left, M.U_left]
  U_right s := by
    change fromBlocks _ _ _ _ * (fromBlocks _ _ _ _)ᴴ = fromBlocks _ _ _ _
    rw [fromBlocks_conjTranspose, fromBlocks_multiply]; simp [L.U_right, M.U_right]

omit [CompactSpace X] [T2Space X] in
theorem cls_sum (L : SIso P ι κ) (M : SIso P ι' κ') : (L.sum M).cls = L.cls + M.cls := by
  rw [cls, cls, cls, ← Triple.cls_sum]
  exact congrArg Triple.cls (Triple.ext (fun _ => rfl) (fun _ => rfl) fun _ => rfl)

/-- The clutching data `(q, q, q)` of a projection family. -/
def ofProj (q : C(X, Matrix κ κ ℂ)) (hq : ∀ x, q x * q x = q x) (hqsa : ∀ x, (q x)ᴴ = q x) :
    SIso P κ κ where
  p := q
  q := q
  U := q.comp P.sphereProj
  p_mul_self := hq
  p_conjTranspose := hqsa
  q_mul_self := hq
  q_conjTranspose := hqsa
  U_left s := by change (q s.1.1)ᴴ * q s.1.1 = q s.1.1; rw [hqsa, hq]
  U_right s := by change q s.1.1 * (q s.1.1)ᴴ = q s.1.1; rw [hqsa, hq]

omit [CompactSpace X] [T2Space X] in
theorem cls_ofProj (hP : P.IsLine) (q : C(X, Matrix κ κ ℂ)) (hq : ∀ x, q x * q x = q x)
    (hqsa : ∀ x, (q x)ᴴ = q x) : (ofProj (P := P) q hq hqsa).cls = 0 :=
  cls_eq_zero_of_const hP _ q fun _ => rfl

/-- The composite of clutching data `p → q` and `q → r`. -/
def comp (L : SIso P ι κ) (M : SIso P κ μ) (h : ∀ x, M.p x = L.q x) : SIso P ι μ where
  p := L.p
  q := M.q
  U := ⟨fun s => M.U s * L.U s, M.U.continuous.matrix_mul L.U.continuous⟩
  p_mul_self := L.p_mul_self
  p_conjTranspose := L.p_conjTranspose
  q_mul_self := M.q_mul_self
  q_conjTranspose := M.q_conjTranspose
  U_left s := (comp_partialIsometry (L.p_mul_self _) (M.q_mul_self _) (L.U_left s) (L.U_right s)
    (by rw [M.U_left, h]) (M.U_right s)).1
  U_right s := (comp_partialIsometry (L.p_mul_self _) (M.q_mul_self _) (L.U_left s) (L.U_right s)
    (by rw [M.U_left, h]) (M.U_right s)).2

/-- The rotation `[[c q, s q], [-s q, c q]]`. -/
def rotBlock (θ : ℝ) (q : Matrix κ κ ℂ) : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ :=
  fromBlocks ((Real.cos θ : ℂ) • q) ((Real.sin θ : ℂ) • q) (-((Real.sin θ : ℂ) • q))
    ((Real.cos θ : ℂ) • q)

omit [CompactSpace X] [T2Space X] in
theorem rotBlock_partialIsometry (θ : ℝ) {q : Matrix κ κ ℂ} (hq : q * q = q) (hqsa : qᴴ = q) :
    (rotBlock θ q)ᴴ * rotBlock θ q = fromBlocks q 0 0 q ∧
      rotBlock θ q * (rotBlock θ q)ᴴ = fromBlocks q 0 0 q := by
  have hcs : (Real.cos θ : ℂ) * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  have hc : star (Real.cos θ : ℂ) = Real.cos θ := Complex.conj_ofReal _
  have hs : star (Real.sin θ : ℂ) = Real.sin θ := Complex.conj_ofReal _
  simp only [rotBlock, fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_neg,
    conjTranspose_smul, hc, hs, hqsa, Matrix.neg_mul, Matrix.mul_neg, neg_neg, smul_mul_smul_comm,
    hq]
  constructor
  all_goals
    simp only [mul_comm (Real.sin θ : ℂ) (Real.cos θ : ℂ)]
    rw [← add_smul, ← add_smul, add_comm ((Real.sin θ : ℂ) * _), hcs, one_smul]
    congr 1 <;> abel

omit [Fintype κ] in
theorem continuous_rotBlock {Z : Type*} [TopologicalSpace Z] {θ : Z → ℝ}
    {q : Z → Matrix κ κ ℂ} (hθ : Continuous θ) (hq : Continuous q) :
    Continuous fun z => rotBlock (θ z) (q z) := by
  have hc : Continuous fun z => (Real.cos (θ z) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp hθ)
  have hs : Continuous fun z => (Real.sin (θ z) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_sin.comp hθ)
  exact Continuous.matrix_fromBlocks (hc.smul hq) (hs.smul hq) (hs.smul hq).neg (hc.smul hq)

/-- **Composition**: the class of a composite of clutching data is the sum of the classes
(rotation `[[cos, sin], [-sin, cos]]` from `(V U) ⊕ 1` to `[[0, V], [-U, 0]]`). -/
theorem cls_comp (hP : P.IsLine) (L : SIso P ι κ) (M : SIso P κ μ) (h : ∀ x, M.p x = L.q x) :
    (L.comp M h).cls = L.cls + M.cls := by
  set Q0 : SIso P κ κ := ofProj L.q L.q_mul_self L.q_conjTranspose
  have hUq : ∀ s, L.q s.1.1 * L.U s = L.U s := L.q_mul_U
  have hUp : ∀ s, L.U s * L.p s.1.1 = L.U s := L.U_mul_p
  have hVq : ∀ s, M.U s * L.q s.1.1 = M.U s := fun s => by rw [← h]; exact M.U_mul_p s
  have hVr : ∀ s, M.q s.1.1 * M.U s = M.U s := M.q_mul_U
  have hqq := L.q_mul_self
  have hrr := M.q_mul_self
  let H : C(unitInterval × P.sphereBundle, Matrix (μ ⊕ κ) (ι ⊕ κ) ℂ) :=
    ⟨fun r => (M.sum Q0).U r.2 * (rotBlock ((r.1 : ℝ) * (Real.pi / 2)) (L.q r.2.1.1) *
      (L.sum Q0).U r.2), ((M.sum Q0).U.continuous.comp continuous_snd).matrix_mul
        ((continuous_rotBlock ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
          (L.q.continuous.comp (P.sphereProj.continuous.comp continuous_snd))).matrix_mul
          ((L.sum Q0).U.continuous.comp continuous_snd))⟩
  have hH : ∀ t s, (H (t, s))ᴴ * H (t, s) = (L.sum Q0).p s.1.1 ∧
      H (t, s) * (H (t, s))ᴴ = ((L.comp M h).sum Q0).q s.1.1 := fun t s => by
    have hB := rotBlock_partialIsometry ((t : ℝ) * (Real.pi / 2)) (L.q_mul_self s.1.1)
      (L.q_conjTranspose _)
    have e2 : (M.sum Q0).p s.1.1 = fromBlocks (L.q s.1.1) 0 0 (L.q s.1.1) := by
      change fromBlocks (M.p _) 0 0 _ = _; rw [h]; rfl
    have hBA := comp_partialIsometry ((L.sum Q0).p_mul_self _) ((L.sum Q0).q_mul_self _)
      ((L.sum Q0).U_left s) ((L.sum Q0).U_right s) hB.1 hB.2
    exact comp_partialIsometry ((L.sum Q0).p_mul_self _) ((M.sum Q0).q_mul_self _) hBA.1 hBA.2
      (((M.sum Q0).U_left s).trans e2) ((M.sum Q0).U_right s)
  let R : SIso P (ι ⊕ κ) (μ ⊕ κ) :=
    { p := (L.sum Q0).p
      q := ((L.comp M h).sum Q0).q
      U := H.comp ⟨fun s => (1, s), by fun_prop⟩
      p_mul_self := (L.sum Q0).p_mul_self
      p_conjTranspose := (L.sum Q0).p_conjTranspose
      q_mul_self := ((L.comp M h).sum Q0).q_mul_self
      q_conjTranspose := ((L.comp M h).sum Q0).q_conjTranspose
      U_left := fun s => (hH 1 s).1
      U_right := fun s => (hH 1 s).2 }
  have e0 : ((L.comp M h).sum Q0).cls = R.cls := by
    refine cls_eq_of_homotopy hP _ R (fun _ => rfl) (fun _ => rfl) H (fun s => ?_)
      (fun _ => rfl) (fun t s => (hH t s).1) (fun t s => (hH t s).2)
    change fromBlocks (M.U s) 0 0 (L.q s.1.1) * (rotBlock (((0 : unitInterval) : ℝ) *
      (Real.pi / 2)) (L.q s.1.1) * fromBlocks (L.U s) 0 0 (L.q s.1.1)) =
      fromBlocks (M.U s * L.U s) 0 0 (L.q s.1.1)
    simp only [rotBlock, Set.Icc.coe_zero, zero_mul, Real.cos_zero, Real.sin_zero,
      Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, neg_zero,
      fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hUq, hqq]
  have e1 : (L.sum M).cls = R.cls := by
    refine cls_eq_of_iso (L.sum M) R (L.sum M).p
      ⟨fun x => fromBlocks 0 (M.q x) (-(L.q x)) 0, Continuous.matrix_fromBlocks continuous_const
        M.q.continuous L.q.continuous.neg continuous_const⟩ (fun x => ?_) (fun x => ?_)
      (fun x => ?_) (fun x => ?_) (fun s => ?_)
    · rw [(L.sum M).p_conjTranspose, (L.sum M).p_mul_self]
    · rw [(L.sum M).p_conjTranspose, (L.sum M).p_mul_self]
      change fromBlocks (L.p x) 0 0 (M.p x) = fromBlocks (L.p x) 0 0 (L.q x)
      rw [h]
    · change (fromBlocks _ _ _ _)ᴴ * fromBlocks _ _ _ _ = fromBlocks (L.q x) 0 0 (M.q x)
      rw [fromBlocks_conjTranspose, fromBlocks_multiply]
      simp [L.q_conjTranspose, M.q_conjTranspose, hqq, hrr]
    · change fromBlocks _ _ _ _ * (fromBlocks _ _ _ _)ᴴ = fromBlocks (M.q x) 0 0 (L.q x)
      rw [fromBlocks_conjTranspose, fromBlocks_multiply]
      simp [L.q_conjTranspose, M.q_conjTranspose, hqq, hrr]
    · change fromBlocks (M.U s) 0 0 (L.q s.1.1) * (rotBlock (((1 : unitInterval) : ℝ) *
        (Real.pi / 2)) (L.q s.1.1) * fromBlocks (L.U s) 0 0 (L.q s.1.1)) *
        fromBlocks (L.p s.1.1) 0 0 (M.p s.1.1) =
        fromBlocks 0 (M.q s.1.1) (-(L.q s.1.1)) 0 * fromBlocks (L.U s) 0 0 (M.U s)
      simp only [rotBlock, Set.Icc.coe_one, one_mul, Real.cos_pi_div_two, Real.sin_pi_div_two,
        Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, fromBlocks_multiply,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul,
        neg_zero, hUq, hqq, h, hVq, hVr, hUp]
  rw [← cls_sum, e1, ← e0, cls_sum, cls_ofProj hP, add_zero]

end SIso

end TopComb.KTheory
