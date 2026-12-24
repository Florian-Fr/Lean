module

public import TopComb.Cech.CircleIsotropy
public import TopComb.GCW.Lifting

/-!
# Extending equivariant maps over polydiscs

Let `T` be a compact abelian group and `χ₁, …, χ_m` characters of `T`. The polydisc is the product
of `m` closed unit discs of the complex plane; `T` acts on the `i`-th factor through `χ_i`. It is
the unit ball of the representation `ℂ_{χ₁} ⊕ ⋯ ⊕ ℂ_{χ_m}` for the maximum norm. This file
contains the step from `m` to `m + 1` for the extension of equivariant maps: a map on the last disc
is determined by its values on a ray if the image of the character is the circle, and on a sector if
the image is a finite cyclic group. This replaces an equivariant cell structure of the ball in the
obstruction theory of T. tom Dieck, *Transformation Groups*, II.4, for linear spheres.

* `TopComb.TorusRep.exists_spread`: equivariant maps from maps on a fundamental set;
* `TopComb.TorusRep.exists_extend_step_of_surjective`,
  `TopComb.TorusRep.exists_extend_step_of_finite`: the induction step.
-/

@[expose] public section

noncomputable section

open Set Topology
open scoped unitInterval

namespace TopComb.TorusRep

/-- The closed unit disc of the complex plane. -/
abbrev Disc : Type := {z : ℂ // ‖z‖ ≤ 1}

instance : CompactSpace Disc := by
  have h : {z : ℂ | ‖z‖ ≤ 1} = Metric.closedBall 0 1 := by ext z; simp
  exact isCompact_iff_compactSpace.mp (h ▸ isCompact_closedBall (0 : ℂ) 1)

/-- Rotation of the disc. -/
def rot (c : Circle) (z : Disc) : Disc := ⟨c * z.1, by
  rw [norm_mul, Circle.norm_coe, one_mul]; exact z.2⟩

/-- The point of the disc on the positive real axis. -/
def ray (r : I) : Disc := ⟨(r.1 : ℂ), by
  rw [Complex.norm_real, Real.norm_of_nonneg r.2.1]; exact r.2.2⟩

theorem rot_one (z : Disc) : rot 1 z = z := Subtype.ext (one_mul _)

theorem rot_mul (c c' : Circle) (z : Disc) : rot (c * c') z = rot c (rot c' z) :=
  Subtype.ext (mul_assoc _ _ _)

theorem norm_rot (c : Circle) (z : Disc) : ‖(rot c z).1‖ = ‖z.1‖ := by
  rw [rot, norm_mul, Circle.norm_coe, one_mul]

theorem norm_ray (r : I) : ‖(ray r).1‖ = r := by
  rw [ray, Complex.norm_real, Real.norm_of_nonneg r.2.1]

@[fun_prop]
theorem continuous_rot : Continuous fun p : Circle × Disc => rot p.1 p.2 :=
  ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

@[fun_prop]
theorem continuous_ray : Continuous ray :=
  (Complex.continuous_ofReal.comp continuous_subtype_val).subtype_mk _

/-- Polar coordinates. -/
theorem exists_polar (z : Disc) : ∃ (c : Circle) (r : I), z = rot c (ray r) := by
  refine ⟨Circle.exp (Complex.arg z.1), ⟨‖z.1‖, norm_nonneg _, z.2⟩, Subtype.ext ?_⟩
  change z.1 = (Circle.exp (Complex.arg z.1) : ℂ) * (‖z.1‖ : ℂ)
  rw [Circle.coe_exp, mul_comm]
  exact (Complex.norm_mul_exp_arg_mul_I z.1).symm

/-- The center of the disc. -/
def zero : Disc := ⟨0, by simp⟩

theorem ray_zero : ray 0 = zero := Subtype.ext (by simp [ray, zero])

theorem ray_eq_zero_iff {r : I} : ray r = zero ↔ r = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, ray_zero]⟩
  have := norm_ray r
  rw [h] at this
  exact Subtype.ext (by simpa [zero] using this.symm)

theorem norm_ray_eq_one_iff {r : I} : ‖(ray r).1‖ = 1 ↔ r = 1 := by
  rw [norm_ray]
  exact ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩

theorem rot_zero (c : Circle) : rot c zero = zero := Subtype.ext (mul_zero _)

theorem rot_eq_zero_iff {c : Circle} {z : Disc} : rot c z = zero ↔ z = zero := by
  refine ⟨fun h => ?_, fun h => by rw [h, rot_zero]⟩
  rw [← rot_one z, ← inv_mul_cancel c, rot_mul, h, rot_zero]

theorem rot_ray_inj {c c' : Circle} {r r' : I} (h : rot c (ray r) = rot c' (ray r')) :
    r = r' ∧ (r ≠ 0 → c = c') := by
  have h1 : r = r' := by
    have := congrArg (fun z : Disc => ‖z.1‖) h
    simp only [norm_rot, norm_ray] at this
    exact Subtype.ext this
  subst h1
  refine ⟨rfl, fun hr => ?_⟩
  have h2 : (c : ℂ) * (r.1 : ℂ) = c' * (r.1 : ℂ) := congrArg Subtype.val h
  refine Circle.ext (mul_right_cancel₀ ?_ h2)
  exact Complex.ofReal_ne_zero.mpr fun h0 => hr (Subtype.ext h0)

section Spread

variable {G C Z Y : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace C]
  [CompactSpace C] [TopologicalSpace Z] [T2Space Z] [TopologicalSpace Y] [MulAction G Z]
  [ContinuousSMul G Z] [MulAction G Y] [ContinuousSMul G Y]

/-- **Maps from a fundamental set.** Let `c : C → Z` be a map from a compact space such that the
translates of `c(C)` cover `Z`. A map on `C` which is compatible with the action extends to a unique
equivariant map on `Z`. -/
theorem exists_spread (c : C(C, Z)) (hc : ∀ z, ∃ (g : G) (x : C), g • c x = z) (F : C(C, Y))
    (hF : ∀ (g g' : G) x x', g • c x = g' • c x' → g • F x = g' • F x') :
    ∃ F' : C(Z, Y), (∀ (g : G) z, F' (g • z) = g • F' z) ∧ ∀ x, F' (c x) = F x := by
  let q : C(G × C, Z) := ⟨fun p => p.1 • c p.2, by fun_prop⟩
  have hq : IsQuotientMap q := IsQuotientMap.of_surjective_continuous
    (fun z => by obtain ⟨g, x, h⟩ := hc z; exact ⟨(g, x), h⟩) q.continuous
  let φ : C(G × C, Y) := ⟨fun p => p.1 • F p.2, by fun_prop⟩
  have hφ : Function.FactorsThrough φ q := fun p p' h => hF _ _ _ _ h
  have key (g : G) (x : C) : hq.lift φ hφ (g • c x) = g • F x :=
    DFunLike.congr_fun (hq.lift_comp φ hφ) (g, x)
  refine ⟨hq.lift φ hφ, fun g z => ?_, fun x => ?_⟩
  · obtain ⟨g', x, rfl⟩ := hc z
    rw [← mul_smul, key, key, mul_smul]
  · rw [← one_smul G (c x), key, one_smul]

end Spread

/-- A space with the trivial action. -/
def Triv (Q : Type*) : Type _ := Q

instance {Q : Type*} [TopologicalSpace Q] : TopologicalSpace (Triv Q) := ‹TopologicalSpace Q›

instance {Q : Type*} [TopologicalSpace Q] [CompactSpace Q] : CompactSpace (Triv Q) :=
  ‹CompactSpace Q›

instance {Q : Type*} [TopologicalSpace Q] [T2Space Q] : T2Space (Triv Q) := ‹T2Space Q›

section Action

variable {T : Type*} [CommGroup T] [TopologicalSpace T]

instance {Q : Type*} : MulAction T (Triv Q) where
  smul _ q := q
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

omit [TopologicalSpace T] in
theorem smul_triv {Q : Type*} (g : T) (q : Triv Q) : g • q = q := rfl

instance {Q : Type*} [TopologicalSpace Q] : ContinuousSMul T (Triv Q) := ⟨continuous_snd⟩

/-- The unit disc with the action of `T` through the character `χ`. -/
def CharDisc (_ : T →ₜ* Circle) : Type := Disc

instance (χ : T →ₜ* Circle) : TopologicalSpace (CharDisc χ) :=
  inferInstanceAs (TopologicalSpace Disc)

instance (χ : T →ₜ* Circle) : CompactSpace (CharDisc χ) := inferInstanceAs (CompactSpace Disc)

instance (χ : T →ₜ* Circle) : T2Space (CharDisc χ) := inferInstanceAs (T2Space Disc)

instance (χ : T →ₜ* Circle) : MulAction T (CharDisc χ) where
  smul g z := rot (χ g) z
  one_smul z := (congrArg (fun c => rot c z) (map_one χ)).trans (rot_one z)
  mul_smul g g' z := (congrArg (fun c => rot c z) (map_mul χ g g')).trans (rot_mul _ _ z)

theorem smul_charDisc (χ : T →ₜ* Circle) (g : T) (z : CharDisc χ) :
    g • z = (rot (χ g) z : Disc) := rfl

instance (χ : T →ₜ* Circle) : ContinuousSMul T (CharDisc χ) :=
  ⟨continuous_rot.comp ((χ.continuous.comp continuous_fst).prodMk continuous_snd)⟩

/-- **The extension property** of a pair `(P, S)` of `T`-spaces with respect to the subgroup `H` and
the `T`-space `Y`: every `H`-map `S → Y` extends to an `H`-map `P → Y`. -/
def Extends (H : Subgroup T) (P : Type*) [TopologicalSpace P] [MulAction T P] (S : Set P)
    (Y : Type*) [TopologicalSpace Y] [MulAction T Y] : Prop :=
  ∀ f : P → Y, ContinuousOn f S → (∀ h ∈ H, ∀ p ∈ S, f (h • p) = h • f p) →
    ∃ F : C(P, Y), (∀ h ∈ H, ∀ p, F (h • p) = h • F p) ∧ ∀ p ∈ S, F p = f p

/-- The boundary of `I × P`. -/
def cylBoundary {P : Type*} (S : Set P) : Set (Triv I × P) :=
  {p | p.1 = (0 : I) ∨ p.1 = (1 : I) ∨ p.2 ∈ S}

theorem isClosed_cylBoundary {P : Type*} [TopologicalSpace P] {S : Set P} (hS : IsClosed S) :
    IsClosed (cylBoundary S) :=
  (isClosed_singleton.preimage continuous_fst).union
    ((isClosed_singleton.preimage continuous_fst).union (hS.preimage continuous_snd))

/-- The subset of `P × D` on which a map is given in the induction step. -/
def discBoundary {P : Type*} (S : Set P) (χ : T →ₜ* Circle) : Set (P × CharDisc χ) :=
  {p | p.1 ∈ S ∨ ‖(show Disc from p.2).1‖ = 1 ∨ p.2 = zero}

variable {P : Type*} [TopologicalSpace P] {S : Set P}

/-- The ray in the disc. -/
def rayMap (P : Type*) [TopologicalSpace P] (χ : T →ₜ* Circle) :
    C(Triv I × P, P × CharDisc χ) :=
  ⟨fun p => (p.2, ray p.1), continuous_snd.prodMk (continuous_ray.comp continuous_fst)⟩

theorem rayMap_mem (χ : T →ₜ* Circle) {p : Triv I × P} :
    rayMap P χ p ∈ discBoundary S χ ↔ p ∈ cylBoundary S := by
  have h1 : ray p.1 = zero ↔ p.1 = (0 : I) := ray_eq_zero_iff
  have h2 : ‖(ray p.1).1‖ = 1 ↔ p.1 = (1 : I) := norm_ray_eq_one_iff
  change p.2 ∈ S ∨ ‖(ray p.1).1‖ = 1 ∨ ray p.1 = zero ↔
    p.1 = (0 : I) ∨ p.1 = (1 : I) ∨ p.2 ∈ S
  tauto

/-- The sector of angle `2π / n` in the disc. -/
def sectorMap (P : Type*) [TopologicalSpace P] (χ : T →ₜ* Circle) (n : ℕ) :
    C(Triv I × Triv I × P, P × CharDisc χ) :=
  ⟨fun p => (p.2.2, rot (Circle.exp (2 * Real.pi * (show I from p.1).1 / n)) (ray p.2.1)),
    (continuous_snd.comp continuous_snd).prodMk (continuous_rot.comp
      ((Circle.exp.continuous.comp (((continuous_const.mul
        (continuous_subtype_val.comp continuous_fst))).div_const _)).prodMk
        (continuous_ray.comp (continuous_fst.comp continuous_snd))))⟩

theorem sectorMap_mem (χ : T →ₜ* Circle) (n : ℕ) {p : Triv I × Triv I × P} :
    sectorMap P χ n p ∈ discBoundary S χ ↔ p.2 ∈ cylBoundary S := by
  rw [← rayMap_mem χ]
  let c := Circle.exp (2 * Real.pi * (show I from p.1).1 / n)
  change p.2.2 ∈ S ∨ ‖(rot c (ray p.2.1)).1‖ = 1 ∨ rot c (ray p.2.1) = zero ↔
    p.2.2 ∈ S ∨ ‖(ray p.2.1).1‖ = 1 ∨ ray p.2.1 = zero
  rw [norm_rot]
  exact or_congr_right (or_congr_right rot_eq_zero_iff)

variable [IsTopologicalGroup T] [CompactSpace T] {Y : Type*} [CompactSpace P] [T2Space P]
  [MulAction T P] [ContinuousSMul T P] [TopologicalSpace Y] [MulAction T Y] [ContinuousSMul T Y]
  {H : Subgroup T}

omit [IsTopologicalGroup T] in
/-- **The induction step, first case**: the character maps `H` onto the circle. -/
theorem exists_extend_step_of_surjective (hH : IsClosed (H : Set T)) (χ : T →ₜ* Circle)
    (hS : ∀ h ∈ H, ∀ p, h • p ∈ S ↔ p ∈ S) (hχ : ∀ c, ∃ h ∈ H, χ h = c)
    (h₁ : Extends (H ⊓ χ.toMonoidHom.ker) (Triv I × P) (cylBoundary S) Y) :
    Extends H (P × CharDisc χ) (discBoundary S χ) Y := by
  intro f hf hfH
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  obtain ⟨F, hF, hFf⟩ := h₁ (f ∘ rayMap P χ)
    (hf.comp (rayMap P χ).continuous.continuousOn fun p hp => (rayMap_mem χ).mpr hp) (by
      rintro h ⟨hh, hk⟩ p hp
      change f (rayMap P χ (h • p)) = h • f (rayMap P χ p)
      rw [← hfH h hh _ ((rayMap_mem χ).mpr hp)]
      refine congrArg f (Prod.ext rfl ?_)
      change ray p.1 = rot (χ h) (ray p.1)
      rw [show χ h = 1 from hk, rot_one])
  have hc (z : P × CharDisc χ) : ∃ (g : H) (x : Triv I × P), g • rayMap P χ x = z := by
    obtain ⟨c, r, h⟩ := exists_polar z.2
    obtain ⟨g, hg, rfl⟩ := hχ c
    refine ⟨⟨g, hg⟩, (r, g⁻¹ • z.1), Prod.ext (smul_inv_smul _ _) h.symm⟩
  obtain ⟨F', hF', hFF'⟩ := exists_spread (G := H) (rayMap P χ) hc F (by
    rintro ⟨g, hg⟩ ⟨g', hg'⟩ ⟨r, x⟩ ⟨r', x'⟩ h
    have h1 : g • x = g' • x' := congrArg Prod.fst h
    obtain ⟨rfl, h2⟩ := rot_ray_inj (congrArg Prod.snd h : rot (χ g) (ray r) = rot (χ g') (ray r'))
    change g • F (r, x) = g' • F (r, x')
    have hx : x' = (g'⁻¹ * g) • x := by rw [mul_smul, h1, inv_smul_smul]
    by_cases hr : r = (0 : I)
    · have hm (y : P) : ((r, y) : Triv I × P) ∈ cylBoundary S := .inl hr
      rw [hFf _ (hm x), hFf _ (hm x'), Function.comp_apply, Function.comp_apply,
        ← hfH g hg _ ((rayMap_mem χ).mpr (hm x)), ← hfH g' hg' _ ((rayMap_mem χ).mpr (hm x'))]
      exact congrArg f h
    · have hk : g'⁻¹ * g ∈ H ⊓ χ.toMonoidHom.ker := by
        refine ⟨H.mul_mem (H.inv_mem hg') hg, ?_⟩
        change χ (g'⁻¹ * g) = 1
        rw [map_mul, map_inv, h2 hr, inv_mul_cancel]
      have h3 := hF _ hk (r, x)
      rw [hx]
      change g • F (r, x) = g' • F ((g'⁻¹ * g) • (r, x))
      rw [h3, ← mul_smul, mul_inv_cancel_left])
  refine ⟨F', fun h hh z => hF' ⟨h, hh⟩ z, fun z hz => ?_⟩
  obtain ⟨⟨g, hg⟩, x, rfl⟩ := hc z
  have hx : rayMap P χ x ∈ discBoundary S χ := by
    rcases hz with h | h | h
    · exact .inl ((hS g hg _).mp h)
    · exact .inr (.inl ((norm_rot _ _).symm.trans h))
    · refine .inr (.inr ?_)
      exact rot_eq_zero_iff.mp (h : rot (χ g) (ray x.1) = zero)
  rw [hF', hFF', hFf _ ((rayMap_mem χ).mp hx)]
  exact (hfH g hg _ hx).symm

omit [IsTopologicalGroup T] in
/-- **The induction step, second case**: the image of `H` under the character is finite of order
`n`, with the generator `χ(h₀) = exp(2πi/n)`. -/
theorem exists_extend_step_of_finite (hH : IsClosed (H : Set T)) (χ : T →ₜ* Circle)
    (hS : ∀ h ∈ H, ∀ p, h • p ∈ S ↔ p ∈ S) (hSc : IsClosed S) {n : ℕ} (hn : 0 < n)
    (hχ : ∀ h ∈ H, χ h ^ n = 1) {h₀ : T} (hh₀ : h₀ ∈ H) (hχ₀ : χ h₀ = Circle.exp (2 * Real.pi / n))
    (h₁ : Extends (H ⊓ χ.toMonoidHom.ker) (Triv I × P) (cylBoundary S) Y)
    (h₂ : Extends (H ⊓ χ.toMonoidHom.ker) (Triv I × Triv I × P) (cylBoundary (cylBoundary S)) Y) :
    Extends H (P × CharDisc χ) (discBoundary S χ) Y := by
  classical
  intro f hf hfH
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  -- the map on the ray
  obtain ⟨F, hF, hFf⟩ := h₁ (f ∘ rayMap P χ)
    (hf.comp (rayMap P χ).continuous.continuousOn fun p hp => (rayMap_mem χ).mpr hp) (by
      rintro h ⟨hh, hk⟩ p hp
      change f (rayMap P χ (h • p)) = h • f (rayMap P χ p)
      rw [← hfH h hh _ ((rayMap_mem χ).mpr hp)]
      refine congrArg f (Prod.ext rfl ?_)
      change ray p.1 = rot (χ h) (ray p.1)
      rw [show χ h = 1 from hk, rot_one])
  have hcyl (h : T) (hh : h ∈ H) (p : Triv I × P) : h • p ∈ cylBoundary S ↔ p ∈ cylBoundary S :=
    or_congr Iff.rfl (or_congr Iff.rfl (hS h hh p.2))
  have hzero (q : Triv I × P) : sectorMap P χ n ((0 : I), q) = rayMap P χ q := by
    refine Prod.ext rfl ?_
    change rot (Circle.exp (2 * Real.pi * ((0 : I) : ℝ) / n)) (ray q.1) = ray q.1
    rw [Set.Icc.coe_zero, mul_zero, zero_div, Circle.exp_zero, rot_one]
  have hone (q : Triv I × P) : sectorMap P χ n ((1 : I), h₀ • q) = h₀ • rayMap P χ q := by
    refine Prod.ext rfl ?_
    change rot (Circle.exp (2 * Real.pi * ((1 : I) : ℝ) / n)) (ray q.1) = rot (χ h₀) (ray q.1)
    rw [Set.Icc.coe_one, mul_one, hχ₀]
  -- the map on the boundary of the sector
  let g : Triv I × Triv I × P → Y := fun q =>
    if q.1 = (0 : I) then F q.2 else if q.1 = (1 : I) then h₀ • F (h₀⁻¹ • q.2)
      else f (sectorMap P χ n q)
  have hg₀ (q : Triv I × P) : g ((0 : I), q) = F q := ite_eq_left rfl
  have hg₁ (q : Triv I × P) : g ((1 : I), q) = h₀ • F (h₀⁻¹ • q) := by
    exact (ite_eq_right (one_ne_zero : (1 : I) ≠ 0)).trans (ite_eq_left rfl)
  have hg₂ (q : Triv I × Triv I × P) (hq : q.2 ∈ cylBoundary S) : g q = f (sectorMap P χ n q) := by
    obtain ⟨s, q⟩ := q
    by_cases h0 : s = (0 : I)
    · subst h0
      rw [hg₀, hFf q hq, hzero]
      rfl
    by_cases h1 : s = (1 : I)
    · subst h1
      have hq' : h₀⁻¹ • q ∈ cylBoundary S := (hcyl _ (H.inv_mem hh₀) _).mpr hq
      rw [hg₁, hFf _ hq', Function.comp_apply, ← hfH h₀ hh₀ _ ((rayMap_mem χ).mpr hq'), ← hone,
        smul_inv_smul]
    · exact (ite_eq_right h0).trans (ite_eq_right h1)
  have hgc : ContinuousOn g (cylBoundary (cylBoundary S)) := by
    have c₀ : IsClosed {q : Triv I × Triv I × P | q.1 = (0 : I)} :=
      isClosed_singleton.preimage continuous_fst
    have c₁ : IsClosed {q : Triv I × Triv I × P | q.1 = (1 : I)} :=
      isClosed_singleton.preimage continuous_fst
    have c₂ : IsClosed {q : Triv I × Triv I × P | q.2 ∈ cylBoundary S} :=
      (isClosed_cylBoundary hSc).preimage continuous_snd
    refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_ c₁ c₂) c₀
      (c₁.union c₂)
    · refine (F.continuous.comp continuous_snd).continuousOn.congr ?_
      rintro ⟨_, q⟩ rfl
      exact hg₀ q
    · refine (((F.continuous.comp (continuous_const_smul h₀⁻¹)).const_smul h₀).comp
        continuous_snd).continuousOn.congr ?_
      rintro ⟨_, q⟩ rfl
      exact hg₁ q
    · exact (hf.comp (sectorMap P χ n).continuous.continuousOn
        fun q hq => (sectorMap_mem χ n).mpr hq).congr hg₂
  obtain ⟨F₂, hF₂, hF₂g⟩ := h₂ g hgc (by
    rintro h ⟨hh, hk⟩ ⟨s, q⟩ hq
    change g (s, h • q) = h • g (s, q)
    rcases hq with (rfl : s = (0 : I)) | (rfl : s = (1 : I)) | hq
    · rw [hg₀, hg₀, hF h ⟨hh, hk⟩]
    · rw [hg₁, hg₁, smul_comm h₀⁻¹ h q, hF h ⟨hh, hk⟩, smul_comm]
    · change q ∈ cylBoundary S at hq
      rw [hg₂ (s, q) hq, hg₂ (s, h • q) ((hcyl h hh q).mpr hq),
        ← hfH h hh _ ((sectorMap_mem χ n).mpr hq)]
      refine congrArg f (Prod.ext rfl ?_)
      change rot _ _ = rot (χ h) (rot _ _)
      rw [show χ h = 1 from hk, rot_one]
      rfl)
  have hc (z : P × CharDisc χ) : ∃ (g : H) (x : Triv I × Triv I × P),
      g • sectorMap P χ n x = z := by
    obtain ⟨c, r, h⟩ := exists_polar z.2
    let t : ℝ := Complex.arg c * n / (2 * Real.pi)
    let k : H := (⟨h₀, hh₀⟩ : H) ^ ⌊t⌋
    refine ⟨k, ((⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ : I), r, k⁻¹ • z.1),
      Prod.ext (smul_inv_smul _ _) (Eq.trans ?_ h.symm)⟩
    change rot (χ (k : T)) (rot (Circle.exp (2 * Real.pi * Int.fract t / n)) (ray r)) = _
    rw [← rot_mul]
    congr 1
    have h1 : χ (k : T) = Circle.exp (⌊t⌋ * (2 * Real.pi / n)) := by
      change χ (((⟨h₀, hh₀⟩ : H) ^ ⌊t⌋ : H) : T) = _
      rw [Subgroup.coe_zpow, map_zpow, hχ₀, ← Circle.exp_zsmul, zsmul_eq_mul]
    rw [h1, ← Circle.exp_add]
    conv_rhs => rw [← Circle.exp_arg c]
    congr 1
    have h2 : (⌊t⌋ : ℝ) + Int.fract t = t := Int.floor_add_fract t
    calc (⌊t⌋ : ℝ) * (2 * Real.pi / n) + 2 * Real.pi * Int.fract t / n
        = (⌊t⌋ + Int.fract t) * (2 * Real.pi / n) := by ring
      _ = Complex.arg c := by
        rw [h2]
        change Complex.arg c * n / (2 * Real.pi) * (2 * Real.pi / n) = _
        field_simp
  -- the two edges of the sector
  have hedge (k : T) (hk : k ∈ H) (hχk : χ k = χ h₀) (q : Triv I × P) :
      F₂ ((1 : I), k • q) = k • F₂ ((0 : I), q) := by
    have hk' : h₀⁻¹ * k ∈ H ⊓ χ.toMonoidHom.ker := by
      refine ⟨H.mul_mem (H.inv_mem hh₀) hk, ?_⟩
      change χ (h₀⁻¹ * k) = 1
      rw [map_mul, map_inv, hχk, inv_mul_cancel]
    rw [hF₂g _ (.inr (.inl rfl)), hF₂g _ (.inl rfl), hg₀, hg₁, ← mul_smul, hF _ hk', ← mul_smul,
      mul_inv_cancel_left]
  obtain ⟨F', hF', hFF'⟩ := exists_spread (G := H) (sectorMap P χ n) hc F₂ (by
    rintro ⟨a, ha⟩ ⟨a', ha'⟩ ⟨s, r, x⟩ ⟨s', r', x'⟩ h
    let e (s : I) : Circle := Circle.exp (2 * Real.pi * s.1 / n)
    have h1 : a • x = a' • x' := congrArg Prod.fst h
    have h2 : rot (χ a) (rot (e s) (ray r)) = rot (χ a') (rot (e s') (ray r')) :=
      congrArg Prod.snd h
    rw [← rot_mul, ← rot_mul] at h2
    obtain ⟨rfl, h2'⟩ := rot_ray_inj h2
    change a • F₂ (s, r, x) = a' • F₂ (s', r, x')
    by_cases hr : r = (0 : I)
    · have hm (y : P) : ((r, y) : Triv I × P) ∈ cylBoundary S := .inl hr
      rw [hF₂g _ (.inr (.inr (hm x))), hF₂g _ (.inr (.inr (hm x'))), hg₂ _ (hm x), hg₂ _ (hm x'),
        ← hfH a ha _ ((sectorMap_mem χ n).mpr (hm x)),
        ← hfH a' ha' _ ((sectorMap_mem χ n).mpr (hm x'))]
      exact congrArg f h
    have h3 := h2' hr
    have hx : x' = (a'⁻¹ * a) • x := by rw [mul_smul, h1, inv_smul_smul]
    have hx' : x = (a⁻¹ * a') • x' := by rw [mul_smul, ← h1, inv_smul_smul]
    have h4 : χ (a'⁻¹ * a) * e s = e s' := by
      rw [map_mul, map_inv, mul_assoc, h3, inv_mul_cancel_left]
    have h5 : ∃ m : ℤ, s'.1 - s.1 = m := by
      have h6 : e s' ^ n = e s ^ n := by
        rw [← h4, mul_pow, hχ _ (H.mul_mem (H.inv_mem ha') ha), one_mul]
      have h7 (s : I) : e s ^ n = Circle.exp (2 * Real.pi * s.1) := by
        change Circle.exp (2 * Real.pi * s.1 / n) ^ n = _
        rw [← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hn0]
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp ((h7 s').symm.trans (h6.trans (h7 s)))
      refine ⟨m, ?_⟩
      have h8 : (2 * Real.pi) ≠ 0 := by positivity
      refine mul_left_cancel₀ h8 ?_
      rw [mul_sub, hm]
      ring
    obtain ⟨m, hm⟩ := h5
    have hs := s.2
    have hs' := s'.2
    have hm1 : m ≤ 1 := by
      have : (m : ℝ) ≤ 1 := by rw [← hm]; linarith [hs.1, hs'.2]
      exact_mod_cast this
    have hm2 : -1 ≤ m := by
      have : (-1 : ℝ) ≤ m := by rw [← hm]; linarith [hs.2, hs'.1]
      exact_mod_cast this
    have he (s : I) : s.1 = 0 → e s = 1 := fun h => by
      change Circle.exp (2 * Real.pi * s.1 / n) = 1
      rw [h, mul_zero, zero_div, Circle.exp_zero]
    have he' (s : I) : s.1 = 1 → e s = χ h₀ := fun h => by
      change Circle.exp (2 * Real.pi * s.1 / n) = _
      rw [h, mul_one, hχ₀]
    obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    · have e1 : s'.1 = 0 := by push_cast at hm; linarith [hs.2, hs'.1]
      have e2 : s.1 = 1 := by push_cast at hm; linarith [hs.2, hs'.1]
      have h6 : χ (a⁻¹ * a') = χ h₀ := by
        rw [he s' e1, he' s e2] at h4
        rw [show a⁻¹ * a' = (a'⁻¹ * a)⁻¹ by group, map_inv]
        exact inv_eq_of_mul_eq_one_right h4
      have h7 := hedge _ (H.mul_mem (H.inv_mem ha) ha') h6 (r, x')
      obtain rfl : s = (1 : I) := Subtype.ext e2
      obtain rfl : s' = (0 : I) := Subtype.ext e1
      rw [hx']
      change a • F₂ ((1 : I), (a⁻¹ * a') • ((r, x') : Triv I × P)) = _
      rw [h7, ← mul_smul, mul_inv_cancel_left]
    · have e1 : s = s' := Subtype.ext (by push_cast at hm; linarith)
      subst e1
      have hk : a'⁻¹ * a ∈ H ⊓ χ.toMonoidHom.ker :=
        ⟨H.mul_mem (H.inv_mem ha') ha, mul_eq_right.mp h4⟩
      rw [hx]
      change _ = a' • F₂ ((a'⁻¹ * a) • ((s, r, x) : Triv I × Triv I × P))
      rw [hF₂ _ hk, ← mul_smul, mul_inv_cancel_left]
    · have e1 : s.1 = 0 := by push_cast at hm; linarith [hs.1, hs'.2]
      have e2 : s'.1 = 1 := by push_cast at hm; linarith [hs.1, hs'.2]
      have h6 : χ (a'⁻¹ * a) = χ h₀ := by
        rw [he s e1, he' s' e2, mul_one] at h4
        exact h4
      have h7 := hedge _ (H.mul_mem (H.inv_mem ha') ha) h6 (r, x)
      obtain rfl : s = (0 : I) := Subtype.ext e1
      obtain rfl : s' = (1 : I) := Subtype.ext e2
      rw [hx]
      change _ = a' • F₂ ((1 : I), (a'⁻¹ * a) • ((r, x) : Triv I × P))
      rw [h7, ← mul_smul, mul_inv_cancel_left])
  refine ⟨F', fun h hh z => hF' ⟨h, hh⟩ z, fun z hz => ?_⟩
  obtain ⟨⟨a, ha⟩, x, rfl⟩ := hc z
  have hx : sectorMap P χ n x ∈ discBoundary S χ := by
    rcases hz with h | h | h
    · exact .inl ((hS a ha _).mp h)
    · exact .inr (.inl ((norm_rot _ _).symm.trans h))
    · refine .inr (.inr ?_)
      exact rot_eq_zero_iff.mp (h : rot (χ a) (rot (Circle.exp
        (2 * Real.pi * (show I from x.1).1 / n)) (ray x.2.1)) = zero)
  have hx' := (sectorMap_mem χ n).mp hx
  rw [hF', hFF', hF₂g _ (.inr (.inr hx')), hg₂ _ hx']
  exact (hfH a ha _ hx).symm

end Action

end TopComb.TorusRep
