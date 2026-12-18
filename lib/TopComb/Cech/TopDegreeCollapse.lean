module

public import TopComb.Cech.TopDegree

@[expose] public section

/-!
# The collapse of `W⁺` onto a sphere and finite coverings

Bredon, *Introduction to Compact Transformation Groups*, Section III.9, pp. 154–158: Theorems
III.9.2 and III.9.3 ask for a covering of `X` whose nerve cohomology maps onto `Ȟⁿ(X, A)`. For a
connected open set `W ⊆ ℝⁿ` and a closed ball `D = B̄(c, r) ⊆ W`, `r > 0`:

* `Cech.onePointCollapse W c r : W⁺ → (ℝⁿ)⁺`: the blow-up `x ↦ c + r (r − ‖x − c‖)⁻¹ (x − c)`
  on the open ball `B(c, r)` and `∞` on `W⁺ − B(c, r)`. Composed with the collapse
  `(ℝⁿ)⁺ → W⁺` (`Cech.onePointRestrict W`) it is the blow-up `Cech.onePointBlowUp c r 1` of
  `(ℝⁿ)⁺`, which is homotopic to the identity relative to `∞`; since `(ℝⁿ)⁺ → W⁺` is a quotient
  map, the collapse is continuous (`Cech.continuous_onePointCollapse`), and it induces a bijection
  `Ȟⁿ((ℝⁿ)⁺, ∞; M) → Ȟⁿ(W⁺, ∞; M)` (`Cech.bijective_cohomologyMap_onePointCollapse`).
* `Cech.exists_finite_covering_onePoint`: for a finitely generated coefficient module `M` there
  is a finite open covering `𝒰` of `W⁺` with `Hⁿ(K(𝒰), K(𝒰|∞); M) → Ȟⁿ(W⁺, ∞; M)` onto and
  `W⁺ − B(c, r)` inside one member: the pullback of a finite covering of `(ℝⁿ)⁺` carrying
  `Ȟⁿ((ℝⁿ)⁺, ∞; M)` (`Cech.exists_finite_surjective_toCohomology_onePoint`). Every refinement of
  `𝒰` has the same property (`Cech.surjective_toCohomology_of_refines`).
-/

noncomputable section

open Set CategoryTheory Limits Metric Topology
open scoped OnePoint

namespace TopComb.Cech

universe u v

open GCovering

section Collapse

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Set V}

variable (W) in
/-- **The collapse `W⁺ → V⁺` onto a ball**: the blow-up `x ↦ c + r (r − ‖x − c‖)⁻¹ (x − c)` of
the open ball `B(c, r)` onto `V`, and `∞` on the other points of `W⁺`. -/
def onePointCollapse (c : V) (r : ℝ) (z : OnePoint W) : OnePoint V :=
  z.elim ∞ fun w => blowUpFun c r 1 (w : V)

@[simp]
theorem onePointCollapse_infty (c : V) (r : ℝ) : onePointCollapse W c r ∞ = ∞ :=
  rfl

/-- **The collapse after the collapse `V⁺ → W⁺` is the blow-up of `V⁺`**, for `B(c, r) ⊆ W`. -/
theorem onePointCollapse_onePointRestrict {c : V} {r : ℝ} (hB : ball c r ⊆ W) (z : OnePoint V) :
    onePointCollapse W c r (onePointRestrict W z) = onePointBlowUp c r 1 z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe x =>
    by_cases hx : x ∈ W
    · rw [onePointRestrict_coe_of_mem hx]
      rfl
    · rw [onePointRestrict_coe_of_notMem hx, onePointBlowUp_coe, blowUpFun, one_mul,
        ite_eq_right (fun h => hx (hB (mem_ball_iff_norm.2 h)))]
      rfl

/-- The collapse sends `W⁺ − B(c, r)` to `∞`. -/
theorem compl_onePointTrace_subset_preimage_onePointCollapse (c : V) (r : ℝ) :
    (onePointTrace W (ball c r))ᶜ ⊆ onePointCollapse W c r ⁻¹' {∞} := by
  intro z hz
  induction z using OnePoint.rec with
  | infty => rfl
  | coe w =>
    have hw : ¬ ‖(w : V) - c‖ < r := fun h =>
      hz (mem_onePointTrace.2 (mem_ball_iff_norm.2 h))
    change blowUpFun c r 1 (w : V) = ∞
    rw [blowUpFun, one_mul, ite_eq_right hw]

/-- The collapse sends `∞` to `∞`. -/
theorem singleton_infty_subset_preimage_onePointCollapse (c : V) (r : ℝ) :
    ({∞} : Set (OnePoint W)) ⊆ onePointCollapse W c r ⁻¹' {∞} := by
  rintro _ rfl
  rfl

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- The collapse `V⁺ → W⁺` is onto. -/
theorem surjective_onePointRestrict : Function.Surjective (onePointRestrict W) := by
  intro z
  induction z using OnePoint.rec with
  | infty => exact ⟨∞, rfl⟩
  | coe w => exact ⟨(w : V), onePointRestrict_coe_of_mem w.2⟩

variable [ProperSpace V]

/-- **The collapse `W⁺ → V⁺` is continuous**, for an open set `W` containing `B(c, r)`, `r > 0`:
composed with the quotient map `V⁺ → W⁺` it is the blow-up of `V⁺`. -/
theorem continuous_onePointCollapse (hW : IsOpen W) {c : V} {r : ℝ} (hr : 0 < r)
    (hB : ball c r ⊆ W) : Continuous (onePointCollapse W c r) := by
  have := hW.locallyCompactSpace
  have hq : IsQuotientMap (onePointRestrict W) :=
    ((continuous_onePointRestrict hW).isClosedMap).isQuotientMap
      (continuous_onePointRestrict hW) surjective_onePointRestrict
  refine hq.continuous_iff.2 ?_
  have e : onePointCollapse W c r ∘ onePointRestrict W = onePointBlowUpMap c hr :=
    funext fun z => onePointCollapse_onePointRestrict hB z
  rw [e]
  exact (onePointBlowUpMap c hr).continuous

variable {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (i : ℕ)

/-- **The blow-up acts trivially** on `Ȟⁱ(V⁺, ∞; M)`: it is homotopic to the identity relative
to `∞`. -/
theorem cohomologyMap_onePointBlowUpMap (c : V) {r : ℝ} (hr : 0 < r)
    (x : cohomology PUnit.{1} (OnePoint V) {∞} M i) :
    (cohomologyMap .rel M i (onePointBlowUpMap c hr).continuous (punit_equivariant _)
      (fun p hp => by rw [mem_singleton_iff.1 hp]; rfl :
        ({∞} : Set (OnePoint V)) ⊆ onePointBlowUpMap c hr ⁻¹' {∞})).hom x = x := by
  have e := cohomologyMap_eq_of_homotopy (k := .rel) (M := M) (n := i)
    (onePointBlowUpHomotopy c hr (f := onePointBlowUpMap c hr) fun _ => rfl)
    (A := {∞}) (B := {∞}) (fun t p hp => by rw [mem_singleton_iff.1 hp]; rfl)
    (fun p hp => by rw [mem_singleton_iff.1 hp]; rfl) (fun p hp => hp)
  have e' := e.trans (cohomologyMap_eq_id (k := .rel) (M := M) (n := i)
    (ContinuousMap.id (OnePoint V)).continuous (fun _ _ => rfl) rfl (A := {∞}) _)
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e') x

end Collapse

section Euclidean

variable {n : ℕ} {W : Set (EuclideanSpace ℝ (Fin n))} {R : Type v} [CommRing R]
  (M : ModuleCat.{v} R)

/-- **The collapse induces a bijection in the top degree** (Bredon, p. 156, proof of Theorem
III.9.4): for a nonempty connected open set `W ⊆ ℝⁿ` and `B(c, r) ⊆ W`, `r > 0`, the collapse
`W⁺ → (ℝⁿ)⁺` of `W⁺ − B(c, r)` to `∞` induces a bijection
`Ȟⁿ((ℝⁿ)⁺, ∞; M) → Ȟⁿ(W⁺, ∞; M)`: it is inverse to the map of the collapse `(ℝⁿ)⁺ → W⁺`. -/
theorem bijective_cohomologyMap_onePointCollapse (hW : IsOpen W) (hWc : _root_.IsPreconnected W)
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hB : ball c r ⊆ W) :
    Function.Bijective (cohomologyMap .rel M n (continuous_onePointCollapse hW hr hB)
      (punit_equivariant _) (singleton_infty_subset_preimage_onePointCollapse c r)).hom := by
  have hne : W.Nonempty := ⟨c, hB (mem_ball_self hr)⟩
  have hj := bijective_cohomologyMap_onePointRestrict_infty M hW hWc hne
  have hinv : ∀ x, (cohomologyMap .rel M n (continuous_onePointRestrict hW) (punit_equivariant _)
      (singleton_infty_subset_preimage_onePointRestrict W)).hom
      ((cohomologyMap .rel M n (continuous_onePointCollapse hW hr hB) (punit_equivariant _)
        (singleton_infty_subset_preimage_onePointCollapse c r)).hom x) = x := fun x =>
    (cohomologyMap_cohomologyMap_apply M n (continuous_onePointRestrict hW)
      (continuous_onePointCollapse hW hr hB) (onePointBlowUpMap c hr).continuous
      (fun z => onePointCollapse_onePointRestrict hB z) _ _ _ x).trans
      (cohomologyMap_onePointBlowUpMap M n c hr x)
  exact ⟨fun x y hxy => (hinv x).symm.trans ((congrArg _ hxy).trans (hinv y)),
    fun y => ⟨_, hj.1 (hinv _)⟩⟩

/-- **A finite covering of `W⁺` carrying the top degree, with the outside of a ball in one
member** (Bredon, p. 156, proof of Theorem III.9.4): for a nonempty connected open set
`W ⊆ ℝⁿ`, a ball `B(c, r) ⊆ W`, `r > 0`, and a finitely generated coefficient module `M`, there is
a finite open covering `𝒰` of `W⁺` such that `Hⁿ(K(𝒰), K(𝒰|∞); M) → Ȟⁿ(W⁺, ∞; M)` is onto and
`W⁺ − B(c, r)` lies in a member of `𝒰`: the pullback along the collapse `W⁺ → (ℝⁿ)⁺` of a finite
covering of `(ℝⁿ)⁺` carrying `Ȟⁿ((ℝⁿ)⁺, ∞; M)`. -/
theorem exists_finite_covering_onePoint (hW : IsOpen W) (hWc : _root_.IsPreconnected W)
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hB : ball c r ⊆ W) [Module.Finite R M] :
    ∃ 𝒰 : Covering (OnePoint W), 𝒰.sets.Finite ∧
      Function.Surjective (toCohomology .rel {∞} M n 𝒰).hom ∧
      ∃ U ∈ 𝒰.sets, (onePointTrace W (ball c r))ᶜ ⊆ U := by
  obtain ⟨𝒱, hfin, hsurj⟩ :=
    exists_finite_surjective_toCohomology_onePoint finrank_euclideanSpace_fin M
  have hcont := continuous_onePointCollapse hW hr hB
  let 𝒰 := 𝒱.comap (onePointCollapse W c r) hcont (punit_equivariant _)
  refine ⟨𝒰, ?_, fun y => ?_, ?_⟩
  · refine (hfin.image fun V => onePointCollapse W c r ⁻¹' V).subset fun U hU => ?_
    obtain ⟨⟨V, rfl⟩, -⟩ := mem_comap_sets.1 hU
    exact ⟨V.val, V.mem, rfl⟩
  · obtain ⟨x, rfl⟩ := (bijective_cohomologyMap_onePointCollapse M hW hWc hr hB).2 y
    obtain ⟨a, rfl⟩ := hsurj x
    have hp := isProjectionAlong_comapProjection hcont (punit_equivariant _) 𝒱
    have hA := singleton_infty_subset_preimage_onePointCollapse (W := W) c r
    exact ⟨_, (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (toCohomology_comp_cohomologyMap hcont (punit_equivariant _) hp hA)) a).symm⟩
  · obtain ⟨V₀, hV₀, hinf⟩ := 𝒱.exists_mem ∞
    refine ⟨onePointCollapse W c r ⁻¹' V₀, mem_comap_sets.2
      ⟨⟨⟨V₀, hV₀, ∞, hinf⟩, rfl⟩, ∞, hinf⟩, fun z hz => ?_⟩
    have h := compl_onePointTrace_subset_preimage_onePointCollapse c r hz
    rw [mem_preimage, mem_singleton_iff] at h
    rw [mem_preimage, h]
    exact hinf

end Euclidean

end TopComb.Cech
