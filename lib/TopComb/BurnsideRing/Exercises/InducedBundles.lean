module

public import TopComb.BurnsideRing.CartanBundleSupport
public import Mathlib.LinearAlgebra.Trace

/-!
# Equivariant bundles induced from a subgroup which fixes a point

Let `G` be a finite group which acts on a discrete space `X`, let `y` be a point of `X` which is
fixed by the subgroup `C`, and let `V` be a complex representation of `C`. The bundle
`G ×_C V → G/C` is pushed forward along the map `G/C → X`, `aC ↦ ay`. The fibre of the result over
`z` consists of the functions `f : G → V` with `f(a) = 0` unless `ay = z` and with
`h f(ah) = f(a)` for `h ∈ C`.

* `exists_bundle_character`: the character of the fibre representation over `z` at an element `g`
  of the isotropy group of `z` is `|C|⁻¹ ∑ χ_V(h)`, summed over the pairs `(a, h)` with `ay = z`
  and `ah = ga`.
* `exists_discreteK_character`: the same for elements of the representation ring of `C`.
* `character_fibreK_smul`: the characters of the fibres over the points of an orbit.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti MulAction

namespace TopComb.BurnsideRing

/-- The trace of an endomorphism of a space of functions `T → V` is the sum of the traces of its
diagonal blocks. -/
lemma trace_functions {T V : Type*} [Fintype T] [DecidableEq T] [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (Φ : (T → V) →ₗ[ℂ] (T → V)) :
    LinearMap.trace ℂ (T → V) Φ = ∑ t, LinearMap.trace ℂ V
      ((LinearMap.proj t).comp (Φ.comp (LinearMap.single ℂ (fun _ => V) t))) := by
  classical
  let b := Module.finBasis ℂ V
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basis fun _ : T => b), Matrix.trace,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    Pi.basis_repr, Pi.basis_apply]
  rfl

universe v w

variable {G : Type v} [Group G] {X : Type w} [MulAction G X]

namespace InducedBundle

variable {C : Subgroup G} (V : FDRep ℂ C) {T : Type} (s : T ≃ G) (y : X)

/-- The fibre over `z` of the induced bundle: functions `f` with values in `V`, supported on the
elements `a` with `a y = z`, such that `h f(ah) = f(a)` for `h ∈ C`. The group `G` is replaced by
a set `T` in bijection with it. -/
def fibre (z : X) : Submodule ℂ (T → V.V) where
  carrier := {f | (∀ t, s t • y ≠ z → f t = 0) ∧
    ∀ (t : T) (h : C), V.ρ h (f (s.symm (s t * h))) = f t}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => map_zero _⟩
  add_mem' := fun {f f'} hf hf' => ⟨fun t ht => by
    rw [Pi.add_apply, hf.1 t ht, hf'.1 t ht, add_zero], fun t h => by
    rw [Pi.add_apply, map_add, hf.2, hf'.2, Pi.add_apply]⟩
  smul_mem' := fun c f hf => ⟨fun t ht => by
    rw [Pi.smul_apply, hf.1 t ht, smul_zero], fun t h => by
    rw [Pi.smul_apply, map_smul, hf.2, Pi.smul_apply]⟩

variable {V s y}

lemma mem_fibre {z : X} {f : T → V.V} : f ∈ fibre V s y z ↔ (∀ t, s t • y ≠ z → f t = 0) ∧
    ∀ (t : T) (h : C), V.ρ h (f (s.symm (s t * h))) = f t := Iff.rfl

variable (V s y)

/-- Translation by `g` as a map from the fibre over `z` to the fibre over `gz`. -/
def shift {z z' : X} (g : G) (h : g • z = z') : fibre V s y z →ₗ[ℂ] fibre V s y z' :=
  ((LinearMap.funLeft ℂ V.V fun t => s.symm (g⁻¹ * s t)).comp
    (fibre V s y z).subtype).codRestrict _ fun f => ⟨fun t ht => f.2.1 _ fun h1 => ht (by
      rw [s.apply_symm_apply, mul_smul, inv_smul_eq_iff] at h1
      rw [h1, h]), fun t c => by
      change V.ρ c (f.1 (s.symm (g⁻¹ * s (s.symm (s t * c))))) = f.1 (s.symm (g⁻¹ * s t))
      rw [← f.2.2 (s.symm (g⁻¹ * s t)) c, s.apply_symm_apply, s.apply_symm_apply, mul_assoc]⟩

lemma shift_apply {z z' : X} (g : G) (h : g • z = z') (f : fibre V s y z) (t : T) :
    (shift V s y g h f).1 t = f.1 (s.symm (g⁻¹ * s t)) := rfl

variable [Finite T]

/-- The equivariant bundle over `X` induced from the representation `V` of a subgroup. -/
def bundle : DiscreteBundle ℂ G X where
  obj z := FGModuleCat.of ℂ (fibre V s y z.back)
  map {_ _} a := FGModuleCat.ofHom (shift V s y (a.hom : G) a.map_val)
  map_id z := by
    apply FGModuleCat.hom_ext
    refine LinearMap.ext fun f => Subtype.ext (funext fun t => ?_)
    change f.1 (s.symm ((1 : G)⁻¹ * s t)) = f.1 t
    rw [inv_one, one_mul, s.symm_apply_apply]
  map_comp {_ _ _} a b := by
    apply FGModuleCat.hom_ext
    refine LinearMap.ext fun f => Subtype.ext (funext fun t => ?_)
    change f.1 (s.symm (((b.hom : G) * (a.hom : G))⁻¹ * s t)) =
      f.1 (s.symm ((a.hom : G)⁻¹ * s (s.symm ((b.hom : G)⁻¹ * s t))))
    rw [s.apply_symm_apply, mul_inv_rev, mul_assoc]

section Trace

variable [Finite C] {y} (hy : ∀ h ∈ C, h • y = y)

include hy

open scoped Classical in
/-- The projection of all functions onto the fibre: restrict the support and average over `C`. -/
def average [Fintype C] (z : X) : (T → V.V) →ₗ[ℂ] fibre V s y z :=
  (LinearMap.pi fun t => if s t • y = z then (Nat.card C : ℂ)⁻¹ • ∑ h : C,
    (V.ρ h).comp (LinearMap.proj (s.symm (s t * h))) else 0).codRestrict _ fun f => by
      have hpt : ∀ (t : T) (h : C), s (s.symm (s t * h)) • y = s t • y := fun t h => by
        rw [s.apply_symm_apply, mul_smul, hy h h.2]
      refine ⟨fun t ht => ?_, fun t c => ?_⟩
      · rw [LinearMap.pi_apply, ite_eq_right ht, LinearMap.zero_apply]
      · rw [LinearMap.pi_apply, LinearMap.pi_apply, hpt]
        split_ifs with h
        · rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, LinearMap.sum_apply,
            LinearMap.sum_apply, map_sum]
          congr 1
          refine Fintype.sum_equiv (Equiv.mulLeft c) _ _ fun h' => ?_
          change V.ρ c (V.ρ h' (f _)) = V.ρ (c * h') (f (s.symm (s t * (c * h' : C))))
          rw [map_mul V.ρ, s.apply_symm_apply, mul_assoc]
          rfl
        · rw [LinearMap.zero_apply, map_zero]

omit hy [Finite T] [Finite C] in
lemma sum_apply_of_mem [Fintype C] {z : X} (f : fibre V s y z) (t : T) :
    ∑ h : C, V.ρ h (f.1 (s.symm (s t * h))) = (Nat.card C : ℂ) • f.1 t := by
  rw [Finset.sum_congr rfl fun h _ => f.2.2 t h, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]

omit [Finite T] in
open scoped Classical in
lemma average_apply_of_mem [Fintype C] {z : X} (f : fibre V s y z) :
    average V s hy z f.1 = f := by
  have hC : (Nat.card C : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  refine Subtype.ext (funext fun t => ?_)
  change (if s t • y = z then _ else 0 : (T → V.V) →ₗ[ℂ] V.V) f.1 = f.1 t
  split_ifs with h
  · rw [LinearMap.smul_apply, LinearMap.sum_apply]
    refine (congrArg _ (sum_apply_of_mem V s f t)).trans ?_
    rw [smul_smul, inv_mul_cancel₀ hC, one_smul]
  · rw [LinearMap.zero_apply, f.2.1 t h]

open scoped Classical in
/-- The trace of the translation by an element of the isotropy group of `z` on the fibre over
`z`. -/
lemma trace_shift [Fintype C] [Fintype T] {z : X} (g : G) (hg : g • z = z) :
    LinearMap.trace ℂ _ (shift V s y g hg) = (Nat.card C : ℂ)⁻¹ *
      ∑ t : T, ∑ h : C, if s t • y = z ∧ s t * h = g * s t then V.character h else 0 := by
  have h1 : (average V s hy z).comp (fibre V s y z).subtype = LinearMap.id :=
    LinearMap.ext fun f => average_apply_of_mem V s hy f
  have h2 : LinearMap.trace ℂ _ (shift V s y g hg) = LinearMap.trace ℂ (T → V.V)
      ((fibre V s y z).subtype.comp ((shift V s y g hg).comp (average V s hy z))) := by
    rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, h1, LinearMap.comp_id]
  rw [h2, trace_functions, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h3 : (LinearMap.proj t).comp (((fibre V s y z).subtype.comp
      ((shift V s y g hg).comp (average V s hy z))).comp
        (LinearMap.single ℂ (fun _ => V.V) t)) = (Nat.card C : ℂ)⁻¹ • ∑ h : C,
      if s t • y = z ∧ s t * h = g * s t then V.ρ h else 0 := by
    refine LinearMap.ext fun x => ?_
    change (if s (s.symm (g⁻¹ * s t)) • y = z then _ else 0 : (T → V.V) →ₗ[ℂ] V.V)
      (Pi.single t x) = _
    rw [s.apply_symm_apply]
    have h4 : (g⁻¹ * s t) • y = z ↔ s t • y = z := by
      rw [mul_smul, inv_smul_eq_iff, hg]
    by_cases h : s t • y = z
    · rw [ite_eq_left (h4.mpr h), LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.sum_apply,
        LinearMap.sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      change V.ρ c (Pi.single (M := fun _ => V.V) t x (s.symm (g⁻¹ * s t * c))) = _
      have h5 : s.symm (g⁻¹ * s t * c) = t ↔ s t * c = g * s t := by
        rw [Equiv.symm_apply_eq, mul_assoc, inv_mul_eq_iff_eq_mul]
      by_cases h6 : s t * c = g * s t
      · rw [ite_eq_left ⟨h, h6⟩, h5.mpr h6, Pi.single_eq_same]
      · rw [ite_eq_right fun h7 => h6 h7.2, Pi.single_eq_of_ne fun h7 => h6 (h5.mp h7), map_zero,
          LinearMap.zero_apply]
    · rw [ite_eq_right fun h7 => h (h4.mp h7), LinearMap.zero_apply, LinearMap.smul_apply,
        LinearMap.sum_apply, Finset.sum_eq_zero, smul_zero]
      intro c _
      rw [ite_eq_right fun h7 => h h7.1, LinearMap.zero_apply]
  rw [h3, map_smul, map_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · rfl
  · exact map_zero _

end Trace

end InducedBundle

variable [Fintype G] {C : Subgroup G} {y : X}

open scoped Classical in
/-- Let `y` be a point fixed by the subgroup `C`. Every representation `V` of `C` gives an
equivariant bundle over `X`, induced along the map `G/C → X`, `aC ↦ ay`, whose fibre characters are
given by the formula for induced characters. -/
theorem exists_bundle_character [Fintype C] (hy : ∀ h ∈ C, h • y = y) (V : FDRep ℂ C) :
    ∃ B : DiscreteBundle ℂ G X, ∀ (z : X) (g : stabilizer G z),
      ((fibreBundle ℂ G z).obj B).character g = (Nat.card C : ℂ)⁻¹ *
        ∑ a : G, ∑ h : C, if a • y = z ∧ a * h = g * a then V.character h else 0 := by
  let s : Fin (Fintype.card G) ≃ G := (Fintype.equivFin G).symm
  refine ⟨InducedBundle.bundle V s y, fun z g => ?_⟩
  refine (InducedBundle.trace_shift V s hy (g : G) g.2).trans ?_
  congr 1
  exact Fintype.sum_equiv s _ _ fun t => rfl

open scoped Classical in
/-- Let `y` be a point fixed by the subgroup `C`. For every element `v` of the representation ring
of `C` there is an element of `K_G(X)` whose fibre characters are given by the formula for induced
characters. -/
theorem exists_discreteK_character [Fintype C] (hy : ∀ h ∈ C, h • y = y) (v : repRing ℂ C) :
    ∃ x : DiscreteK ℂ G X, ∀ (z : X) (g : stabilizer G z),
      repRingCharacter ℂ _ (fibreK ℂ G z x) g = (Nat.card C : ℂ)⁻¹ *
        ∑ a : G, ∑ h : C, if a • y = z ∧ a * h = g * a then repRingCharacter ℂ C v h else 0 := by
  obtain ⟨V, W, rfl⟩ := SplitK0.exists_eq_sub v
  obtain ⟨B, hB⟩ := exists_bundle_character hy V
  obtain ⟨D, hD⟩ := exists_bundle_character hy W
  refine ⟨bundleClass ℂ G X B - bundleClass ℂ G X D, fun z g => ?_⟩
  rw [map_sub, fibreK_bundleClass, fibreK_bundleClass, map_sub, Pi.sub_apply, repRingCharacter_of,
    repRingCharacter_of, hB, hD, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  split_ifs
  · rw [map_sub, Pi.sub_apply, repRingCharacter_of, repRingCharacter_of]
  · exact sub_zero _

omit [Fintype G] in
/-- The character of the fibre over `az` at `aga⁻¹` is the character of the fibre over `z` at
`g`. -/
theorem character_fibreK_smul (x : DiscreteK ℂ G X) {z z' : X} (a : G) (hz : a • z = z')
    (g : stabilizer G z) (g' : stabilizer G z') (hg : (g' : G) = a * g * a⁻¹) :
    repRingCharacter ℂ _ (fibreK ℂ G z' x) g' = repRingCharacter ℂ _ (fibreK ℂ G z x) g := by
  have key : ∀ B : DiscreteBundle ℂ G X, ((fibreBundle ℂ G z').obj B).character g' =
      ((fibreBundle ℂ G z).obj B).character g := fun B => by
    let i : ActionCategory.objEquiv G X z ⟶ ActionCategory.objEquiv G X z' :=
      Functor.Elements.homMk a hz
    let e : B.obj (ActionCategory.objEquiv G X z) ≅ B.obj (ActionCategory.objEquiv G X z') :=
      B.mapIso (asIso i)
    let γ : ActionCategory.objEquiv G X z ⟶ ActionCategory.objEquiv G X z :=
      (stabilizerInclusion G z).map (X := SingleObj.star _) (Y := SingleObj.star _) g
    let γ' : ActionCategory.objEquiv G X z' ⟶ ActionCategory.objEquiv G X z' :=
      (stabilizerInclusion G z').map (X := SingleObj.star _) (Y := SingleObj.star _) g'
    have h1 : i ≫ γ' = γ ≫ i := Functor.Elements.Hom.ext (by
      change (g' : G) * a = a * g
      rw [hg, inv_mul_cancel_right])
    have h2 : B.map i ≫ B.map γ' = B.map γ ≫ B.map i := by
      rw [← B.map_comp, h1, B.map_comp]
    let l := FGModuleCat.isoToLinearEquiv e
    let φ : Module.End ℂ (B.obj (ActionCategory.objEquiv G X z)) := (B.map γ).hom.hom
    let φ' : Module.End ℂ (B.obj (ActionCategory.objEquiv G X z')) := (B.map γ').hom.hom
    have h3 : φ' = l.conj φ := by
      refine LinearMap.ext fun u => ?_
      obtain ⟨w, rfl⟩ := l.surjective u
      rw [LinearEquiv.conj_apply_apply, l.symm_apply_apply]
      exact congrArg (fun f => f.hom.hom w) h2
    change LinearMap.trace ℂ _ φ' = LinearMap.trace ℂ _ φ
    rw [h3, LinearMap.trace_conj']
  obtain ⟨B, D, h⟩ := SplitK0.exists_eq_sub (show SplitK0 (DiscreteBundle ℂ G X) from x)
  change x = bundleClass ℂ G X B - bundleClass ℂ G X D at h
  rw [h]
  simp only [map_sub, fibreK_bundleClass, Pi.sub_apply, repRingCharacter_of, key]

end TopComb.BurnsideRing
