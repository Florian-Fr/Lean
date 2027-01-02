import TauCeti.Topology.Grassmannian.SphereBundle.Basic
import TauCeti.Topology.Algebra.GroupAction.OrbitTrivialization
import TauCeti.AlgebraicTopology.Singular.Fibration.Sphere
import SphericalRips.RipsCircleHom

/-!
# Associated bundles over the two-sphere

Let `G = SO(3)` act on the unit sphere `S² ⊂ ℝ³` by matrices, and let `K ⊆ G` be the stabilizer of
the pole `e₀` (the first coordinate vector), the rotations about the axis through `e₀`. For a space
`T` with a continuous action of `K` this module builds the associated bundle

`G ×_K T = (G × T) / K`,  `k • (g, t) = (g k⁻¹, k • t)`,

with its projection `[g, t] ↦ g e₀` to `S²` and the left action of `G`. These are the spaces
`M_p = SO(3) ×_{SO(2)} T_p` of the manuscript (Section `sec:marked`), and also the space
`A = SO(3)/C₃` of regular tetrahedra with a marked apex, for `T = SO(2)/C₃`.

* `Bun T`: the associated bundle, `Bun.mk g t` its points, `Bun.proj` the projection.
* `Bun.proj_smul`: the projection is `G`-equivariant.
* `Bun.serreFibration`: the projection is a Serre fibration (it is locally trivial, with local
  sections of `g ↦ g e₀` from `TauCeti.exists_trivialization_specialOrthogonalSphereMap`).
* `Bun.fibreHomeomorph`: the fibre over `e₀` is homeomorphic to `T` through `t ↦ [1, t]`.
* `Bun.map`: a `K`-equivariant map `T → T'` induces a map of bundles over `S²`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open CategoryTheory Topology Matrix Metric Set

namespace SphericalRips.ModelHom

/-! ### The rotation group and the sphere -/

/-- The rotation group `SO(3)`, with coordinates indexed by `Fin (1 + 2)` as in the library's
fibration `SO(1 + n) → Sⁿ`. -/
abbrev SO3 : Type := specialOrthogonalGroup (Fin (1 + 2)) ℝ

/-- The unit sphere `S² ⊂ ℝ³`. -/
abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin (1 + 2))) 1

/-- A rotation applied to a unit vector. -/
def rot (g : SO3) (y : S2) : S2 :=
  TauCeti.finiteOrthonormalFrame.sphereHomeomorph (1 + 2)
    (TauCeti.finiteOrthonormalFrame.unitaryMap ⟨g.1, g.2.1⟩
      ((TauCeti.finiteOrthonormalFrame.sphereHomeomorph (1 + 2)).symm y))

theorem coe_rot (g : SO3) (y : S2) :
    (rot g y : EuclideanSpace ℝ (Fin (1 + 2))) =
      WithLp.toLp 2 ((g : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) *ᵥ
        WithLp.ofLp (y : EuclideanSpace ℝ (Fin (1 + 2)))) :=
  rfl

instance : MulAction SO3 S2 where
  smul := rot
  one_smul y := Subtype.ext (by
    change (rot 1 y : EuclideanSpace ℝ (Fin (1 + 2))) = y
    rw [coe_rot]; simp)
  mul_smul g h y := Subtype.ext (by
    change (rot (g * h) y : EuclideanSpace ℝ (Fin (1 + 2))) = rot g (rot h y)
    rw [coe_rot, coe_rot, coe_rot, WithLp.ofLp_toLp, Submonoid.coe_mul, mulVec_mulVec])

theorem smul_def (g : SO3) (y : S2) : g • y = rot g y := rfl

theorem continuous_rot : Continuous fun p : SO3 × S2 ↦ rot p.1 p.2 :=
  (TauCeti.finiteOrthonormalFrame.sphereHomeomorph (1 + 2)).continuous.comp
    (TauCeti.finiteOrthonormalFrame.continuous_unitaryMap.comp
      (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
        ((TauCeti.finiteOrthonormalFrame.sphereHomeomorph (1 + 2)).symm.continuous.comp
          continuous_snd)))

instance : ContinuousSMul SO3 S2 := ⟨continuous_rot⟩

/-- The pole `e₀` of `S²`. -/
def pole : S2 := TauCeti.specialOrthogonalSphereMap 2 1

theorem smul_pole (g : SO3) : g • pole = TauCeti.specialOrthogonalSphereMap 2 g := by
  apply Subtype.ext
  change (rot g pole : EuclideanSpace ℝ (Fin (1 + 2))) = _
  rw [coe_rot, pole, TauCeti.coe_specialOrthogonalSphereMap,
    TauCeti.coe_specialOrthogonalSphereMap, WithLp.ofLp_toLp]
  congr 1
  rw [← mulVec_single_one, ← mulVec_single_one, OneMemClass.coe_one, one_mulVec]

/-- The rotations fixing the pole: the rotations about the axis through `e₀`. -/
abbrev K : Subgroup SO3 := MulAction.stabilizer SO3 pole

/-- The orbit map `g ↦ g e₀` has continuous local sections around every point. -/
theorem exists_localSection (y : S2) :
    ∃ U : Set S2, IsOpen U ∧ y ∈ U ∧ ∃ s : S2 → SO3, ContinuousOn s U ∧
      ∀ z ∈ U, s z • pole = z := by
  obtain ⟨e, he⟩ := TauCeti.exists_trivialization_specialOrthogonalSphereMap (n := 2) y
  refine ⟨e.baseSet, e.open_baseSet, ?_, fun z ↦ e.toOpenPartialHomeomorph.symm (z, 1),
    ?_, fun z hz ↦ ?_⟩
  · rw [he]
    exact ne_neg_of_mem_unit_sphere ℝ y
  · exact e.toOpenPartialHomeomorph.continuousOn_symm.comp
      (continuousOn_id.prodMk continuousOn_const) fun z hz ↦ by
        rw [e.target_eq]; exact ⟨hz, mem_univ _⟩
  · rw [smul_pole]
    exact e.proj_symm_apply' hz

/-! ### The associated bundle -/

variable (T : Type) [TopologicalSpace T] [MulAction K T]

/-- The product `G × T` on which `K` acts by `k • (g, t) = (g k⁻¹, k • t)`. -/
def BunTot : Type := SO3 × T

instance : TopologicalSpace (BunTot T) := inferInstanceAs (TopologicalSpace (SO3 × T))

instance : MulAction K (BunTot T) where
  smul k p := ((p : SO3 × T).1 * ((k : SO3))⁻¹, k • (p : SO3 × T).2)
  one_smul p := Prod.ext (by change (p : SO3 × T).1 * (1 : SO3)⁻¹ = _; simp)
    (one_smul K (p : SO3 × T).2)
  mul_smul k l p := Prod.ext
    (by change (p : SO3 × T).1 * ((k * l : K) : SO3)⁻¹ = (p : SO3 × T).1 * (l : SO3)⁻¹ * (k : SO3)⁻¹
        simp [mul_assoc])
    (mul_smul k l (p : SO3 × T).2)

theorem BunTot.smul_def (k : K) (p : BunTot T) :
    k • p = (((p : SO3 × T).1 * ((k : SO3))⁻¹, k • (p : SO3 × T).2) : SO3 × T) :=
  rfl

variable [ContinuousSMul K T]

instance : ContinuousConstSMul K (BunTot T) where
  continuous_const_smul k :=
    ((continuous_fst.mul continuous_const).prodMk (continuous_snd.const_smul k) :
      Continuous fun p : SO3 × T ↦ (p.1 * ((k : SO3))⁻¹, k • p.2))

/-- The associated bundle `SO(3) ×_K T`. -/
abbrev Bun : Type := MulAction.orbitRel.Quotient K (BunTot T)

namespace Bun

variable {T}

/-- The point `[g, t]` of the associated bundle. -/
def mk (g : SO3) (t : T) : Bun T := Quotient.mk _ ((g, t) : SO3 × T)

theorem mk_smul (g : SO3) (k : K) (t : T) : mk (g * (k : SO3)) t = mk g (k • t) := by
  apply Quotient.sound
  refine ⟨k⁻¹, ?_⟩
  change ((g * ((k⁻¹ : K) : SO3)⁻¹, k⁻¹ • k • t) : SO3 × T) = (g * (k : SO3), t)
  simp

/-- The quotient map `G × T → G ×_K T`. -/
abbrev q : BunTot T → Bun T := Quotient.mk _

theorem q_eq_mk (p : BunTot T) : q p = mk (p : SO3 × T).1 (p : SO3 × T).2 := rfl

theorem isOpenMap_q : IsOpenMap (q (T := T)) := isOpenMap_quotient_mk'_mul

theorem continuous_q : Continuous (q (T := T)) := continuous_quot_mk

theorem surjective_q : Function.Surjective (q (T := T)) := Quotient.mk_surjective

theorem continuous_mk : Continuous fun p : SO3 × T ↦ mk p.1 p.2 := continuous_q

theorem mk_surjective (x : Bun T) : ∃ g t, mk g t = x := by
  obtain ⟨p, rfl⟩ := surjective_q x
  exact ⟨_, _, rfl⟩

@[elab_as_elim]
theorem ind {P : Bun T → Prop} (h : ∀ g t, P (mk g t)) (x : Bun T) : P x := by
  obtain ⟨g, t, rfl⟩ := mk_surjective x
  exact h g t

theorem mk_eq_mk_iff {g g' : SO3} {t t' : T} :
    mk g t = mk g' t' ↔ ∃ k : K, g' * ((k : SO3))⁻¹ = g ∧ k • t' = t := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Quotient.exact h
    exact ⟨k, (Prod.ext_iff.1 hk).1, (Prod.ext_iff.1 hk).2⟩
  · rintro ⟨k, h1, h2⟩
    exact Quotient.sound ⟨k, Prod.ext h1 h2⟩

/-- The product of the quotient map with a space is a quotient map. -/
theorem isQuotientMap_prodMap_q {Y : Type*} [TopologicalSpace Y] :
    IsQuotientMap (Prod.map (id : Y → Y) (q (T := T))) :=
  (IsOpenMap.prodMap IsOpenMap.id isOpenMap_q).isQuotientMap
    (continuous_id.prodMap continuous_q) (Function.surjective_id.prodMap surjective_q)

/-! #### The projection to the sphere -/

/-- The projection `[g, t] ↦ g e₀`. -/
def proj : Bun T → S2 :=
  Quotient.lift (fun p : BunTot T ↦ (p : SO3 × T).1 • pole) (by
    rintro ⟨g, t⟩ ⟨g', t'⟩ ⟨k, hk⟩
    obtain ⟨h1, -⟩ := Prod.ext_iff.1 hk
    change g' * ((k : SO3))⁻¹ = g at h1
    change g • pole = g' • pole
    rw [← h1, mul_smul, MulAction.mem_stabilizer_iff.1 (inv_mem k.2)])

@[simp] theorem proj_mk (g : SO3) (t : T) : proj (mk g t) = g • pole := rfl

theorem continuous_proj : Continuous (proj (T := T)) :=
  continuous_quot_lift _ ((continuous_fst.comp continuous_id).smul continuous_const :
    Continuous fun p : SO3 × T ↦ p.1 • pole)

/-! #### The action of `G` -/

instance : MulAction SO3 (Bun T) where
  smul a := Quotient.map (fun p : BunTot T ↦ ((a * (p : SO3 × T).1, (p : SO3 × T).2) : SO3 × T))
    (by
      rintro ⟨g, t⟩ ⟨g', t'⟩ ⟨k, hk⟩
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hk
      refine ⟨k, Prod.ext ?_ h2⟩
      change a * g' * ((k : SO3))⁻¹ = a * g
      change g' * ((k : SO3))⁻¹ = g at h1
      rw [mul_assoc, h1])
  one_smul x := by
    induction x using Quotient.inductionOn with
    | h p => exact congrArg (Quotient.mk _) (Prod.ext (one_mul _) rfl)
  mul_smul a b x := by
    induction x using Quotient.inductionOn with
    | h p => exact congrArg (Quotient.mk _) (Prod.ext (mul_assoc _ _ _) rfl)

@[simp] theorem smul_mk (a g : SO3) (t : T) : a • mk g t = mk (a * g) t := rfl

theorem proj_smul (a : SO3) (x : Bun T) : proj (a • x) = a • proj x := by
  induction x using ind with
  | h g t => simp [mul_smul]

instance : ContinuousSMul SO3 (Bun T) where
  continuous_smul := by
    have h : Continuous fun p : SO3 × BunTot T ↦
        q (((p.1 * (p.2 : SO3 × T).1, (p.2 : SO3 × T).2) : SO3 × T) : BunTot T) :=
      continuous_q.comp ((continuous_fst.mul (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd))
    exact (isQuotientMap_prodMap_q (T := T) (Y := SO3)).continuous_iff.2 h

/-! #### Local triviality -/

/-- The fibre of the projection over the pole. -/
abbrev Fib (T : Type) [TopologicalSpace T] [MulAction K T] : Set (Bun T) := proj ⁻¹' {pole}

/-- The projection as a morphism of `TopCat`. -/
def projHom : TopCat.of (Bun T) ⟶ TopCat.of S2 := TopCat.ofHom ⟨proj, continuous_proj⟩

/-- **The associated bundle is locally trivial**, hence a Serre fibration over `S²`. -/
theorem serreFibration [Nonempty T] : TauCeti.TopCat.serreFibrations (projHom (T := T)) := by
  obtain ⟨t⟩ := ‹Nonempty T›
  have h1 : proj (mk (1 : SO3) t) = pole := by simp
  refine TauCeti.TopCat.mem_serreFibrations_of_exists_trivialization
    (F := {e : Bun T // proj e = pole}) fun y ↦ ?_
  obtain ⟨U, hU, hy, s, hs, hsec⟩ := exists_localSection y
  exact ⟨TauCeti.equivariantLocalSectionTrivialization proj continuous_proj proj_smul pole
    ⟨_, h1⟩ U hU s hs hsec, hy⟩

/-! #### The fibre over the pole -/

theorem mem_K_of_mem_fib {p : BunTot T} (hp : q p ∈ Fib T) : (p : SO3 × T).1 ∈ K :=
  MulAction.mem_stabilizer_iff.2 hp

/-- On the preimage of the fibre over the pole, `(k, t) ↦ k • t`. -/
def fibVal (p : q ⁻¹' Fib T) : T := (⟨_, mem_K_of_mem_fib p.2⟩ : K) • ((p : BunTot T) : SO3 × T).2

theorem fibVal_eq {p p' : q ⁻¹' Fib T} (h : q p.1 = q p'.1) : fibVal p = fibVal p' := by
  obtain ⟨⟨g, t⟩, hp⟩ := p
  obtain ⟨⟨g', t'⟩, hp'⟩ := p'
  obtain ⟨k, h1, h2⟩ := mk_eq_mk_iff.1 h
  simp only [fibVal]
  rw [← h2, smul_smul]
  congr 1
  exact Subtype.ext (by simp [← h1])

theorem continuous_fibVal : Continuous (fibVal (T := T)) := by
  have h0 : Continuous fun p : q ⁻¹' Fib T ↦ ((p : BunTot T) : SO3 × T) := continuous_subtype_val
  exact ((continuous_fst.comp h0).subtype_mk _).smul (continuous_snd.comp h0)

/-- The restriction of the quotient map over the fibre is a quotient map. -/
theorem isQuotientMap_restrictPreimage_fib :
    IsQuotientMap ((Fib T).restrictPreimage (q (T := T))) :=
  (isOpenMap_q.restrictPreimage _).isQuotientMap (continuous_q.restrictPreimage)
    (Set.restrictPreimage_surjective _ surjective_q)

/-- The inverse of the fibre inclusion. -/
def fibInv (x : Fib T) : T :=
  fibVal ⟨(surjective_q x.1).choose, by
    change q (surjective_q x.1).choose ∈ Fib T
    rw [(surjective_q x.1).choose_spec]; exact x.2⟩

theorem fibInv_restrict (p : q ⁻¹' Fib T) :
    fibInv ((Fib T).restrictPreimage q p) = fibVal p :=
  fibVal_eq ((surjective_q (q p.1)).choose_spec)

theorem continuous_fibInv : Continuous (fibInv (T := T)) := by
  rw [isQuotientMap_restrictPreimage_fib.continuous_iff]
  exact continuous_fibVal.congr fun p ↦ (fibInv_restrict p).symm

theorem mk_one_mem_fib (t : T) : mk 1 t ∈ Fib T := Set.mem_singleton_iff.2 (one_smul SO3 pole)

/-- The fibre inclusion `t ↦ [1, t]`. -/
def fibIncl (t : T) : Fib T := ⟨mk 1 t, mk_one_mem_fib t⟩

theorem fibInv_mk (t : T) : fibInv (fibIncl t) = t := by
  have h : (((1, t) : SO3 × T) : BunTot T) ∈ q ⁻¹' Fib T := by
    change (1 : SO3) • pole = pole; exact one_smul _ _
  change fibInv ((Fib T).restrictPreimage q ⟨_, h⟩) = t
  rw [fibInv_restrict]
  exact one_smul K t

theorem mk_fibInv (x : Fib T) : mk 1 (fibInv x) = x.1 := by
  obtain ⟨⟨⟨g, t⟩, h⟩, rfl⟩ := (Fib T).restrictPreimage_surjective (surjective_q (T := T)) x
  rw [fibInv_restrict]
  have hg : g ∈ K := mem_K_of_mem_fib (p := ((g, t) : SO3 × T)) h
  change mk 1 ((⟨g, hg⟩ : K) • t) = mk g t
  rw [← mk_smul]; simp

/-- **The fibre over the pole is `T`**, through `t ↦ [1, t]`. -/
def fibreHomeomorph : T ≃ₜ Fib T where
  toFun := fibIncl
  invFun := fibInv
  left_inv := fibInv_mk
  right_inv x := Subtype.ext (mk_fibInv x)
  continuous_toFun := (continuous_mk.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  continuous_invFun := continuous_fibInv

@[simp] theorem coe_fibreHomeomorph (t : T) : (fibreHomeomorph t : Bun T) = mk 1 t := rfl

/-- The fibre over any point `a e₀` is homeomorphic to `T`, through `t ↦ [a, t]`. -/
def fibreAt (a : SO3) : T ≃ₜ (proj (T := T)) ⁻¹' {a • pole} :=
  fibreHomeomorph.trans ((Homeomorph.smul a : Bun T ≃ₜ Bun T).subtype fun x ↦ by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Homeomorph.smul_apply, proj_smul]
    exact ⟨fun h ↦ by rw [h], fun h ↦ smul_left_cancel a h⟩)

@[simp] theorem coe_fibreAt (a : SO3) (t : T) : (fibreAt a t : Bun T) = mk a t := by
  simp [fibreAt]

theorem exists_smul_pole (y : S2) : ∃ a : SO3, a • pole = y := by
  obtain ⟨a, ha⟩ := TauCeti.surjective_specialOrthogonalSphereMap (n := 2) y
  exact ⟨a, (smul_pole a).trans ha⟩

/-! #### Functoriality -/

variable {T' : Type} [TopologicalSpace T'] [MulAction K T'] [ContinuousSMul K T']

/-- A `K`-equivariant map `T → T'` induces the map `[g, t] ↦ [g, f t]` of associated bundles. -/
def map (f : C(T, T')) (hf : ∀ (k : K) t, f (k • t) = k • f t) : C(Bun T, Bun T') where
  toFun := Quotient.map (fun p : BunTot T ↦
      (((p : SO3 × T).1, f (p : SO3 × T).2) : SO3 × T') : BunTot T → BunTot T') (by
    rintro ⟨g, t⟩ ⟨g', t'⟩ ⟨k, hk⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hk
    exact ⟨k, Prod.ext h1 (by
      change k • f t' = f t
      change k • t' = t at h2
      rw [← h2, hf])⟩)
  continuous_toFun := continuous_quot_lift _ (continuous_q.comp
    (continuous_fst.prodMk (f.continuous.comp continuous_snd) :
      Continuous fun p : SO3 × T ↦ (p.1, f p.2)))

@[simp] theorem map_mk (f : C(T, T')) (hf : ∀ (k : K) t, f (k • t) = k • f t) (g : SO3) (t : T) :
    map f hf (mk g t) = mk g (f t) := rfl

theorem proj_map (f : C(T, T')) (hf : ∀ (k : K) t, f (k • t) = k • f t) (x : Bun T) :
    proj (map f hf x) = proj x := by
  induction x using ind with
  | h g t => rfl

theorem map_smul (f : C(T, T')) (hf : ∀ (k : K) t, f (k • t) = k • f t) (a : SO3) (x : Bun T) :
    map f hf (a • x) = a • map f hf x := by
  induction x using ind with
  | h g t => rfl

end Bun

end SphericalRips.ModelHom
