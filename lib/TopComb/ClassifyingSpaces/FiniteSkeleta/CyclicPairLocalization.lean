module

public import TopComb.ClassifyingSpaces.FiniteSkeleta.CyclicSpecializationRing
public import TopComb.ClassifyingSpaces.CircleActions.RelativeCohomologyModule
public import TopComb.Cohomology.BorelPairs

/-!
# The localization theorem for pairs of spaces with an action of a cyclic group of prime order

Let `G = ℤ/p`, `p` prime, `K = 𝔽_p`, let `X` be a `G`-space and `A` an invariant subset. The total
relative cohomology `H_G^*(X, A; K)` is a module over `H^*(BG; K)`. If the restrictions
`H_G^*(X; K) → H_G^*(X^G; K)` and `H_G^*(A; K) → H_G^*(A^G; K)` are isomorphisms after inverting the
class `t ∈ H²(BG; K)`, then so is `H_G^*(X, A; K) → H_G^*(X^G, A^G; K)`. See T. tom Dieck,
*Transformation Groups* (de Gruyter 1987), III.(3.8) and III.(4.2).

* `TopComb.EndLocalIso`: isomorphisms after inverting an endomorphism;
* `TopComb.EndLocalIso.of_exact`: the five lemma for them;
* `TopComb.CyclicPairs.classAction`: the action of a class of `BG` on `H_G^*(X, A; K)`;
* `TopComb.CyclicPairs.endLocalIso_fixedPair`: the localization theorem for pairs.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology Set
open scoped DirectSum

namespace TopComb

/-! ### Isomorphisms after inverting an endomorphism -/

section Algebra

variable {K : Type*} [CommRing K] {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N]
  [Module K N]

/-- A linear map is an isomorphism after inverting the endomorphisms `T` and `T'`: every element of
the kernel is annihilated by a power of `T`, and every element of the target is carried into the
image by a power of `T'`. -/
def EndLocalIso (T : Module.End K M) (T' : Module.End K N) (f : M →ₗ[K] N) : Prop :=
  (∀ x, f x = 0 → ∃ r : ℕ, (T ^ r) x = 0) ∧ ∀ y, ∃ (r : ℕ) (x : M), f x = (T' ^ r) y

/-- A linear map that commutes with two endomorphisms commutes with their powers. -/
theorem map_end_pow {T : Module.End K M} {T' : Module.End K N} {f : M →ₗ[K] N}
    (h : ∀ x, f (T x) = T' (f x)) (r : ℕ) (x : M) : f ((T ^ r) x) = (T' ^ r) (f x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, h, ih]

/-- Powers of an endomorphism applied one after the other. -/
theorem end_pow_pow (T : Module.End K M) (r s : ℕ) (x : M) :
    (T ^ r) ((T ^ s) x) = (T ^ (r + s)) x := by
  rw [pow_add, mul_apply_eq_comp]

/-- An element that is annihilated by a power is annihilated by every larger one. -/
theorem end_pow_eq_zero {T : Module.End K M} {r s : ℕ} (h : r ≤ s) {x : M} (hx : (T ^ r) x = 0) :
    (T ^ s) x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [← end_pow_pow, hx, map_zero]

/-- The elements annihilated by a power of an endomorphism. -/
def powerTorsion (T : Module.End K M) : Submodule K M where
  carrier := {x | ∃ r : ℕ, (T ^ r) x = 0}
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro x y ⟨r, hr⟩ ⟨s, hs⟩
    exact ⟨r + s, by
      rw [map_add, end_pow_eq_zero (Nat.le_add_right r s) hr,
        end_pow_eq_zero (Nat.le_add_left s r) hs, add_zero]⟩
  smul_mem' := by
    rintro c x ⟨r, hr⟩
    exact ⟨r, by rw [map_smul, hr, smul_zero]⟩

/-- The elements that a power of an endomorphism carries into a given submodule `L`, which is mapped
into itself by the endomorphism. -/
def powerPreimage (T : Module.End K M) (L : Submodule K M) (hL : ∀ x ∈ L, T x ∈ L) :
    Submodule K M where
  carrier := {x | ∃ r : ℕ, (T ^ r) x ∈ L}
  zero_mem' := ⟨0, by rw [map_zero]; exact L.zero_mem⟩
  add_mem' := by
    have hp : ∀ (r : ℕ), ∀ x ∈ L, (T ^ r) x ∈ L := by
      intro r
      induction r with
      | zero => exact fun x hx ↦ hx
      | succ r ih =>
        intro x hx
        rw [pow_succ', mul_apply_eq_comp]
        exact hL _ (ih x hx)
    rintro x y ⟨r, hr⟩ ⟨s, hs⟩
    refine ⟨r + s, ?_⟩
    rw [map_add]
    refine L.add_mem ?_ ?_
    · rw [add_comm, ← end_pow_pow]
      exact hp s _ hr
    · rw [← end_pow_pow]
      exact hp r _ hs
  smul_mem' := by
    rintro c x ⟨r, hr⟩
    exact ⟨r, by rw [map_smul]; exact L.smul_mem c hr⟩

namespace EndLocalIso

variable {T : Module.End K M} {T' : Module.End K N} {f : M →ₗ[K] N}

/-- Composition with an isomorphism preserves isomorphisms after inverting an endomorphism. -/
theorem comp_bijective {P : Type*} [AddCommGroup P] [Module K P] {S : Module.End K P}
    (h : EndLocalIso T T' f) {e : N →ₗ[K] P} (he : ∀ x, e (T' x) = S (e x))
    (hb : Function.Bijective e) : EndLocalIso T S (e ∘ₗ f) := by
  refine ⟨fun x hx ↦ h.1 x (hb.1 (hx.trans (map_zero e).symm)), fun y ↦ ?_⟩
  obtain ⟨y, rfl⟩ := hb.2 y
  obtain ⟨r, x, hx⟩ := h.2 y
  exact ⟨r, x, by rw [LinearMap.comp_apply, hx, map_end_pow he]⟩

variable {R H A R' H' A' : Type*} [AddCommGroup R] [Module K R] [AddCommGroup H] [Module K H]
  [AddCommGroup A] [Module K A] [AddCommGroup R'] [Module K R'] [AddCommGroup H'] [Module K H']
  [AddCommGroup A'] [Module K A']
  {j : R →ₗ[K] H} {i : H →ₗ[K] A} {d : A →ₗ[K] R}
  {j' : R' →ₗ[K] H'} {i' : H' →ₗ[K] A'} {d' : A' →ₗ[K] R'}
  {TR : Module.End K R} {TH : Module.End K H} {TA : Module.End K A}
  {TR' : Module.End K R'} {TH' : Module.End K H'} {TA' : Module.End K A'}
  {ρ : R →ₗ[K] R'} {h : H →ₗ[K] H'} {a : A →ₗ[K] A'}

/-- **The five lemma** for exact triangles `R → H → A → R → H` with endomorphisms: a map of
triangles that is an isomorphism on `H` and on `A` after inverting the endomorphisms is one on
`R`. -/
theorem of_exact (hji : Function.Exact j i) (hid : Function.Exact i d) (hdj : Function.Exact d j)
    (hji' : Function.Exact j' i') (hid' : Function.Exact i' d') (hdj' : Function.Exact d' j')
    (hj : ∀ x, j (TR x) = TH (j x)) (hi : ∀ x, i (TH x) = TA (i x))
    (hd : ∀ x, d (TA x) = TR (d x)) (hj' : ∀ x, j' (TR' x) = TH' (j' x))
    (hi' : ∀ x, i' (TH' x) = TA' (i' x)) (hd' : ∀ x, d' (TA' x) = TR' (d' x))
    (hρ : ∀ x, ρ (TR x) = TR' (ρ x)) (hh : ∀ x, h (TH x) = TH' (h x))
    (ha : ∀ x, a (TA x) = TA' (a x))
    (cj : ∀ x, j' (ρ x) = h (j x)) (ci : ∀ x, i' (h x) = a (i x))
    (cd : ∀ x, d' (a x) = ρ (d x)) (HH : EndLocalIso TH TH' h) (HA : EndLocalIso TA TA' a) :
    EndLocalIso TR TR' ρ := by
  refine ⟨fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨r, hr⟩ := HH.1 (j x) (by rw [← cj, hx, map_zero])
    obtain ⟨y, hy⟩ := (hdj ((TR ^ r) x)).1 (by rw [map_end_pow hj, hr])
    obtain ⟨z, hz⟩ := (hid' (a y)).1 (by rw [cd, hy, map_end_pow hρ, hx, map_zero])
    obtain ⟨s, z', hz'⟩ := HH.2 z
    obtain ⟨q, hq⟩ := HA.1 ((TA ^ s) y - i z') (by
      rw [map_sub, ← ci, hz', map_end_pow ha, map_end_pow hi', hz, sub_self])
    refine ⟨q + (s + r), ?_⟩
    have h₁ : d ((TA ^ q) ((TA ^ s) y - i z')) = (TR ^ (q + (s + r))) x := by
      rw [map_end_pow hd, map_sub, map_end_pow hd, hy, (hid (i z')).2 ⟨z', rfl⟩, sub_zero,
        end_pow_pow, end_pow_pow, add_assoc]
    rw [← h₁, hq, map_zero]
  · obtain ⟨r, x, hx⟩ := HH.2 (j' y)
    obtain ⟨s, hs⟩ := HA.1 (i x) (by
      rw [← ci, hx, map_end_pow hi', (hji' (j' y)).2 ⟨y, rfl⟩, map_zero])
    obtain ⟨w, hw⟩ := (hji ((TH ^ s) x)).1 (by rw [map_end_pow hi, hs])
    obtain ⟨v, hv⟩ := (hdj' (ρ w - (TR' ^ (s + r)) y)).1 (by
      rw [map_sub, cj, hw, map_end_pow hh, hx, map_end_pow hj', end_pow_pow, sub_self])
    obtain ⟨q, v', hv'⟩ := HA.2 v
    refine ⟨q + (s + r), (TR ^ q) w - d v', ?_⟩
    rw [map_sub, ← cd, hv', map_end_pow hd', hv, map_end_pow hρ, map_sub, sub_sub_cancel,
      end_pow_pow]

end EndLocalIso

end Algebra

/-- **The localized five lemma for pairs of spaces**: let `f : Q → P` be a map of pairs and `c` a
class of even degree of the ambient space of `P`. If `f^*` is an isomorphism after inverting `c` for
the ambient spaces and for the subspaces, then it is one for the relative cohomology. -/
theorem endLocalIso_map {K : Type} [CommRing K] {P Q : TopPair.{0}} (f : Q ⟶ P) {n : ℕ}
    (hn : Even n) (c : CohomologyGroup K P.fst n)
    (h₁ : EndLocalIso (LinearMap.mulLeft K (cohomologyOf n c))
      (LinearMap.mulLeft K (cohomologyRingMap (TopPair.Hom.fst f) (cohomologyOf n c)))
      (cohomologyRingMap (K := K) (TopPair.Hom.fst f)).toLinearMap)
    (h₂ : EndLocalIso (LinearMap.mulLeft K (cohomologyRingMap P.map (cohomologyOf n c)))
      (LinearMap.mulLeft K (cohomologyRingMap Q.map
        (cohomologyRingMap (TopPair.Hom.fst f) (cohomologyOf n c))))
      (cohomologyRingMap (K := K) (TopPair.Hom.snd f)).toLinearMap) :
    EndLocalIso (Algebra.lsmul K K (PairCohomology.Total K P) (cohomologyOf n c))
      (Algebra.lsmul K K (PairCohomology.Total K Q)
        (cohomologyRingMap (TopPair.Hom.fst f) (cohomologyOf n c)))
      (PairCohomology.map f) := by
  have hc (y : CohomologyRing K P.fst) :
      cohomologyRingMap Q.map (cohomologyRingMap (TopPair.Hom.fst f) y) =
        cohomologyRingMap (TopPair.Hom.snd f) (cohomologyRingMap P.map y) := by
    rw [← cohomologyRingMap_comp, ← cohomologyRingMap_comp, TopPair.Hom.w]
  have hd : cohomologyRingMap (TopPair.Hom.fst f) (cohomologyOf n c) =
      cohomologyOf n (cohomologyMap (TopPair.Hom.fst f) n c) := cohomologyRingMap_of _ n c
  let c' := cohomologyRingMap (TopPair.Hom.fst f) (cohomologyOf n c)
  exact EndLocalIso.of_exact (TH := LinearMap.mulLeft K (cohomologyOf n c))
    (TA := LinearMap.mulLeft K (cohomologyRingMap P.map (cohomologyOf n c)))
    (TH' := LinearMap.mulLeft K c') (TA' := LinearMap.mulLeft K (cohomologyRingMap Q.map c'))
    (i := (cohomologyRingMap (K := K) P.map).toLinearMap)
    (i' := (cohomologyRingMap (K := K) Q.map).toLinearMap)
    PairCohomology.exact_forget PairCohomology.exact_restrict PairCohomology.exact_delta
    PairCohomology.exact_forget PairCohomology.exact_restrict PairCohomology.exact_delta
    (fun x ↦ PairCohomology.forget_smul (cohomologyOf n c) x)
    (fun x ↦ map_mul (cohomologyRingMap P.map) (cohomologyOf n c) x)
    (fun x ↦ (PairCohomology.smul_delta_of_even hn c x).symm)
    (fun x ↦ PairCohomology.forget_smul c' x)
    (fun x ↦ map_mul (cohomologyRingMap Q.map) c' x)
    (fun x ↦ by
      unfold c'
      rw [LinearMap.mulLeft_apply, hd]
      exact (PairCohomology.smul_delta_of_even hn _ x).symm)
    (fun x ↦ PairCohomology.map_smul_along f (cohomologyOf n c) x)
    (fun x ↦ map_mul (cohomologyRingMap (TopPair.Hom.fst f)) (cohomologyOf n c) x)
    (fun x ↦ (map_mul (cohomologyRingMap (TopPair.Hom.snd f))
      (cohomologyRingMap P.map (cohomologyOf n c)) x).trans
        (congrArg (· * cohomologyRingMap (TopPair.Hom.snd f) x) (hc (cohomologyOf n c)).symm))
    (fun x ↦ PairCohomology.forget_map f x) hc
    (fun x ↦ (PairCohomology.map_delta f x).symm) h₁ h₂

namespace CyclicPairs

open Volovikov.Periodicity (Cg Fp BG)
open CyclicCohomologyRing (Coh one)
open BorelCyclicDegrees (Base projB)
open CyclicSpecialization (baseMap)

variable (p : ℕ) [Fact p.Prime]

/-! ### The action of the classes of the classifying space -/

section Absolute

/-- The product with a class of `BG` on `H_G^*(X; K)`. -/
def absoluteAction (X : Type) [TopologicalSpace X] [MulAction (Cg p) X]
    (u : CohomologyRing (ZMod p) (BG p)) :
    Module.End (ZMod p) (CohomologyRing (ZMod p) (Base p X)) :=
  LinearMap.mulLeft (ZMod p) (baseMap p X u)

/-- The powers of the product with a class. -/
theorem absoluteAction_pow (X : Type) [TopologicalSpace X] [MulAction (Cg p) X]
    (u : CohomologyRing (ZMod p) (BG p)) (r : ℕ) (x : CohomologyRing (ZMod p) (Base p X)) :
    (absoluteAction p X u ^ r) x = baseMap p X (u ^ r) * x := by
  rw [absoluteAction, LinearMap.pow_mulLeft, map_pow]
  rfl

variable {X Y : Type} [TopologicalSpace X] [MulAction (Cg p) X] [TopologicalSpace Y]
  [MulAction (Cg p) Y]

/-- The map `H_G^*(X; K) → H_G^*(Y; K)` of an equivariant map `Y → X`. -/
abbrev borelPull (f : EquivariantMap (Cg p) Y X) :
    CohomologyRing (ZMod p) (Base p X) →ₐ[ZMod p] CohomologyRing (ZMod p) (Base p Y) :=
  cohomologyRingMap (TopCat.ofHom (borelMap f))

/-- The map of an equivariant map is the identity on the classes of `BG`. -/
theorem borelPull_baseMap (f : EquivariantMap (Cg p) Y X) (u : CohomologyRing (ZMod p) (BG p)) :
    borelPull p f (baseMap p X u) = baseMap p Y u := by
  rw [borelPull, baseMap, ← cohomologyRingMap_comp]
  exact congrArg (fun g ↦ cohomologyRingMap g u) (TopCat.ext (borelBaseProj_borelMap f))

/-- The map of an equivariant map is compatible with the products with classes of `BG`. -/
theorem borelPull_absoluteAction (f : EquivariantMap (Cg p) Y X)
    (u : CohomologyRing (ZMod p) (BG p)) (x : CohomologyRing (ZMod p) (Base p X)) :
    borelPull p f (absoluteAction p X u x) = absoluteAction p Y u (borelPull p f x) :=
  (map_mul (borelPull p f) _ x).trans
    (congrArg (· * borelPull p f x) (borelPull_baseMap p f u))

/-- Functoriality of the maps of equivariant maps. -/
theorem borelPull_comp {Z : Type} [TopologicalSpace Z] [MulAction (Cg p) Z]
    (f : EquivariantMap (Cg p) Y X) (g : EquivariantMap (Cg p) Z Y)
    (h : EquivariantMap (Cg p) Z X) (hh : ∀ z, h z = f (g z))
    (x : CohomologyRing (ZMod p) (Base p X)) :
    borelPull p g (borelPull p f x) = borelPull p h x := by
  rw [borelPull, borelPull, ← cohomologyRingMap_comp]
  refine congrArg (fun φ ↦ cohomologyRingMap φ x) (TopCat.ext fun z ↦ ?_)
  obtain ⟨⟨e, w⟩, rfl⟩ := borelMk_surjective z
  refine (congrArg (borelMap f) (borelMap_mk g e w)).trans ((borelMap_mk f e (g w)).trans ?_)
  exact (congrArg (borelMk (Cg p) e) (hh w)).symm.trans (borelMap_mk h e w).symm

/-- An equivariant map with an equivariant inverse induces an isomorphism. -/
theorem bijective_borelPull (f : EquivariantMap (Cg p) Y X) (g : EquivariantMap (Cg p) X Y)
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ y, g (f y) = y) : Function.Bijective (borelPull p f) := by
  have h (Z : Type) [TopologicalSpace Z] [MulAction (Cg p) Z]
      (z : CohomologyRing (ZMod p) (Base p Z)) :
      borelPull p (EquivariantMap.id (Cg p) Z) z = z := by
    refine (congrArg (fun φ ↦ cohomologyRingMap (K := ZMod p) φ z) (TopCat.ext fun w ↦ ?_)).trans
      (cohomologyRingMap_id z)
    obtain ⟨⟨e, w⟩, rfl⟩ := borelMk_surjective w
    exact borelMap_mk _ e w
  refine Function.bijective_iff_has_inverse.2 ⟨borelPull p g, fun x ↦ ?_, fun y ↦ ?_⟩
  · exact (borelPull_comp p f g (EquivariantMap.id _ _) (fun x ↦ (hfg x).symm) x).trans (h _ x)
  · exact (borelPull_comp p g f (EquivariantMap.id _ _) (fun y ↦ (hgf y).symm) y).trans (h _ y)

variable {p} {t : Coh p 2}

/-- The classes of the multiplicative set `{1, t, t², …}` are the powers of `t`. -/
theorem exists_eq_pow {u : BorelClass (Cg p) (ZMod p)} (hu : BorelClass.Powers ⟨2, t⟩ u) :
    ∃ r : ℕ, (cohomologyOf u.1 u.2 : CohomologyRing (ZMod p) (BG p)) = cohomologyOf 2 t ^ r := by
  induction hu with
  | one => exact ⟨0, cohomologyOf_one.trans (pow_zero _).symm⟩
  | self => exact ⟨1, (pow_one _).symm⟩
  | mul a b n h _ _ iha ihb =>
    obtain ⟨r, hr⟩ := iha
    obtain ⟨s, hs⟩ := ihb
    exact ⟨r + s, by rw [pow_add, ← hr, ← hs]; exact (cohomologyOf_mul h a.2 b.2).symm⟩

/-- The localized isomorphisms of Borel cohomology in terms of total cohomology. -/
theorem endLocalIso_of_isBorelLocalIso {f : EquivariantMap (Cg p) Y X}
    (hf : IsBorelLocalIso (Fp p) {a | BorelClass.Powers ⟨2, t⟩ a} f) :
    EndLocalIso (absoluteAction p X (cohomologyOf 2 t)) (absoluteAction p Y (cohomologyOf 2 t))
      (borelPull p f).toLinearMap := by
  classical
  have key {Z : Type} [TopologicalSpace Z] [MulAction (Cg p) Z]
      {u : BorelClass (Cg p) (ZMod p)} {r n : ℕ}
      (hr : (cohomologyOf u.1 u.2 : CohomologyRing (ZMod p) (BG p)) = cohomologyOf 2 t ^ r)
      (z : CohomologyGroup (ZMod p) (Base p Z) n) :
      (absoluteAction p Z (cohomologyOf 2 t) ^ r) (cohomologyOf n z) =
        cohomologyOf (u.1 + n) (borelCupAction (ZMod p) (Fp p) u.1 n (u.1 + n) rfl u.2 z) := by
    rw [absoluteAction_pow, ← hr, baseMap, cohomologyRingMap_of, cohomologyOf_mul rfl]
    rfl
  constructor
  · intro x hx
    change x ∈ powerTorsion (absoluteAction p X (cohomologyOf 2 t))
    rw [← DirectSum.sum_support_of x]
    refine Submodule.sum_mem _ fun n _ ↦ ?_
    obtain ⟨u, hu, hz⟩ := hf.1 n (x n)
      ((cohomologyRingMap_apply (TopCat.ofHom (borelMap f)) x n).symm.trans
        (congrArg (fun y : CohomologyRing (ZMod p) (Base p Y) ↦ y n) hx))
    obtain ⟨r, hr⟩ := exists_eq_pow hu
    exact ⟨r, (key hr (x n)).trans ((congrArg (cohomologyOf (u.1 + n)) hz).trans (map_zero _))⟩
  · intro y
    have hy : y ∈ powerPreimage (absoluteAction p Y (cohomologyOf 2 t))
        (LinearMap.range (borelPull p f).toLinearMap) (by
          rintro _ ⟨x, rfl⟩
          exact ⟨_, borelPull_absoluteAction p f _ x⟩) := by
      rw [← DirectSum.sum_support_of y]
      refine Submodule.sum_mem _ fun n _ ↦ ?_
      obtain ⟨u, hu, x, hx⟩ := hf.2 n (y n)
      obtain ⟨r, hr⟩ := exists_eq_pow hu
      refine ⟨r, cohomologyOf (u.1 + n) x, ?_⟩
      exact (cohomologyRingMap_of (TopCat.ofHom (borelMap f)) _ x).trans
        ((congrArg (cohomologyOf (u.1 + n)) hx).trans (key hr (y n)).symm)
    obtain ⟨r, x, hx⟩ := hy
    exact ⟨r, x, hx⟩

end Absolute

/-! ### Pairs -/

section Pairs

variable {X Y : Type} [TopologicalSpace X] [MulAction (Cg p) X] [ContinuousConstSMul (Cg p) X]
  [TopologicalSpace Y] [MulAction (Cg p) Y] [ContinuousConstSMul (Cg p) Y]

/-- The total relative Borel cohomology `H_G^*(X, A; K)`. -/
abbrev BorelTotal (A : SubMulAction (Cg p) X) : Type :=
  PairCohomology.Total (ZMod p) (borelPair A)

variable (A : SubMulAction (Cg p) X) (B : SubMulAction (Cg p) Y)

/-- The projection `X_G → BG`, for the ambient space of the pair. -/
def projPair : (borelPair A).fst ⟶ BG p := projB p X

/-- The homomorphism `H^*(BG; K) → H_G^*(X; K)`, for the ambient space of the pair. -/
def pairBase : CohomologyRing (ZMod p) (BG p) →ₐ[ZMod p]
    CohomologyRing (ZMod p) (borelPair A).fst :=
  cohomologyRingMap (projPair p A)

/-- The product with a class of `BG` on `H_G^*(X, A; K)`. -/
def classAction (u : CohomologyRing (ZMod p) (BG p)) :
    Module.End (ZMod p) (BorelTotal p A) :=
  Algebra.lsmul (ZMod p) (ZMod p) (BorelTotal p A) (pairBase p A u)

/-- The product with a class of `BG`, as a scalar multiplication. -/
theorem classAction_apply (u : CohomologyRing (ZMod p) (BG p)) (x : BorelTotal p A) :
    classAction p A u x = pairBase p A u • x := rfl

/-- The powers of the product with a class. -/
theorem classAction_pow (u : CohomologyRing (ZMod p) (BG p)) (r : ℕ) :
    classAction p A u ^ r = classAction p A (u ^ r) := by
  rw [classAction, classAction, map_pow, map_pow]

variable {A B}

omit [ContinuousConstSMul (Cg p) X] [ContinuousConstSMul (Cg p) Y] in
/-- The restriction `B → A` of an equivariant map `(Y, B) → (X, A)`. -/
def restrictMap (f : EquivariantMap (Cg p) Y X) (h : ∀ y ∈ B, f y ∈ A) :
    EquivariantMap (Cg p) B A where
  toFun y := ⟨f y.1, h y.1 y.2⟩
  continuous_toFun := by fun_prop
  map_smul' g y := Subtype.ext (f.map_smul' g y.1)

/-- The map of pairs `(Y_G, B_G) → (X_G, A_G)` of an equivariant map `(Y, B) → (X, A)`. -/
def borelPairMap (f : EquivariantMap (Cg p) Y X) (h : ∀ y ∈ B, f y ∈ A) :
    borelPair B ⟶ borelPair A :=
  TopPair.ofHom (X := borelPair B) (Y := borelPair A) (TopCat.ofHom (borelMap f))
    (TopCat.ofHom (borelMap (restrictMap p f h)))
    (TopCat.ext fun z ↦ by
      obtain ⟨⟨e, w⟩, rfl⟩ := borelMk_surjective z
      have h₁ : borelMap f (borelMap (Volovikov.subMulActionIncl B) (borelMk (Cg p) e w)) =
          borelMk (Cg p) e (f w.1) := by rw [borelMap_mk, borelMap_mk]; rfl
      have h₂ : borelMap (Volovikov.subMulActionIncl A)
          (borelMap (restrictMap p f h) (borelMk (Cg p) e w)) = borelMk (Cg p) e (f w.1) := by
        rw [borelMap_mk, borelMap_mk]; rfl
      exact h₂.trans h₁.symm)

/-- The map `H_G^*(X, A; K) → H_G^*(Y, B; K)` of an equivariant map `(Y, B) → (X, A)`. -/
abbrev pairPull (f : EquivariantMap (Cg p) Y X) (h : ∀ y ∈ B, f y ∈ A) :
    BorelTotal p A →ₗ[ZMod p] BorelTotal p B :=
  PairCohomology.map (borelPairMap p f h)

/-- The maps of equivariant maps of pairs are linear over `H^*(BG; K)`. -/
theorem pairPull_classAction (f : EquivariantMap (Cg p) Y X) (h : ∀ y ∈ B, f y ∈ A)
    (u : CohomologyRing (ZMod p) (BG p)) (x : BorelTotal p A) :
    pairPull p f h (classAction p A u x) = classAction p B u (pairPull p f h x) :=
  have h₁ : cohomologyRingMap (TopPair.Hom.fst (borelPairMap p f h)) (pairBase p A u) =
      pairBase p B u := borelPull_baseMap p f u
  (PairCohomology.map_smul_along (borelPairMap p f h) (pairBase p A u) x).trans
    (congrArg (fun c : CohomologyRing (ZMod p) (borelPair B).fst ↦ c • pairPull p f h x) h₁)

/-- The map `H_G^*(X, A; K) → H_G^*(X; K)` is linear over `H^*(BG; K)`. -/
theorem forget_classAction (u : CohomologyRing (ZMod p) (BG p)) (x : BorelTotal p A) :
    PairCohomology.forget (ZMod p) (borelPair A) (classAction p A u x) =
      absoluteAction p X u (PairCohomology.forget (ZMod p) (borelPair A) x) :=
  PairCohomology.forget_smul _ x

/-- The connecting map `H_G^*(A; K) → H_G^*(X, A; K)` is linear for classes of `BG` of even
degree. -/
theorem delta_classAction {n : ℕ} (hn : Even n) (u : CohomologyGroup (ZMod p) (BG p) n)
    (y : CohomologyRing (ZMod p) (Base p A)) :
    PairCohomology.delta (ZMod p) (borelPair A) (absoluteAction p A (cohomologyOf n u) y) =
      classAction p A (cohomologyOf n u) (PairCohomology.delta (ZMod p) (borelPair A) y) := by
  have h₁ : pairBase p A (cohomologyOf n u) =
      cohomologyOf n (cohomologyMap (projPair p A) n u) := cohomologyRingMap_of _ n u
  have h₂ : cohomologyRingMap (borelPair A).map (pairBase p A (cohomologyOf n u)) =
      baseMap p A (cohomologyOf n u) :=
    borelPull_baseMap p (Volovikov.subMulActionIncl A) (cohomologyOf n u)
  have h₃ := PairCohomology.smul_delta_of_even hn (cohomologyMap (projPair p A) n u) y
  rw [← h₁, h₂] at h₃
  exact h₃.symm

end Pairs

/-! ### The fixed points of a pair -/

section Fixed

variable {X : Type} [TopologicalSpace X] [MulAction (Cg p) X] (A : SubMulAction (Cg p) X)

/-- The fixed points of an invariant subset, as a subset of the fixed point set. -/
def fixedPart : SubMulAction (Cg p) (fixedSetSubMulAction (Cg p) X) where
  carrier := {x | x.1 ∈ A}
  smul_mem' g _ hx := A.smul_mem g hx

/-- The identification of `X^G ∩ A` with the fixed point set of `A`. -/
def fixedPartMap : EquivariantMap (Cg p) (fixedPart p A) (fixedSetSubMulAction (Cg p) A) where
  toFun x := ⟨⟨x.1.1, x.2⟩, (mem_fixedSetSubMulAction _ _).2 fun g ↦
    Subtype.ext ((mem_fixedSetSubMulAction _ _).1 x.1.2 g)⟩
  continuous_toFun := by fun_prop
  map_smul' _ _ := rfl

/-- The inverse of the identification of `X^G ∩ A` with the fixed point set of `A`. -/
def fixedPartInv : EquivariantMap (Cg p) (fixedSetSubMulAction (Cg p) A) (fixedPart p A) where
  toFun x := ⟨⟨x.1.1, (mem_fixedSetSubMulAction _ _).2 fun g ↦
    congrArg Subtype.val ((mem_fixedSetSubMulAction _ _).1 x.2 g)⟩, x.1.2⟩
  continuous_toFun := by fun_prop
  map_smul' _ _ := rfl

/-- The complement of the fixed point set of `A` is mapped into the complement of the fixed point
set of `X`. -/
def complementMap : EquivariantMap (Cg p)
    (subMulActionCompl (fixedSetSubMulAction (Cg p) A))
    (subMulActionCompl (fixedSetSubMulAction (Cg p) X)) where
  toFun x := ⟨x.1.1, fun h ↦ x.2 ((mem_fixedSetSubMulAction _ _).2 fun g ↦
    Subtype.ext ((mem_fixedSetSubMulAction _ _).1 h g))⟩
  continuous_toFun := by fun_prop
  map_smul' _ _ := rfl

/-- A space with an equivariant map to a space of finite `S`-type is of finite `S`-type. -/
theorem isFiniteSType_of_map {G k : Type} [Group G] [CommRing k] {S : Set (BorelClass G k)}
    {Y Z : Type} [TopologicalSpace Y] [MulAction G Y] [TopologicalSpace Z] [MulAction G Z]
    (f : EquivariantMap G Y Z) (h : IsFiniteSType k S Z) : IsFiniteSType k S Y := by
  obtain ⟨r, U, H, hU, hcov, hH, hmap⟩ := h
  let V (j : Fin r) : SubMulAction G Y :=
    { carrier := {y | f y ∈ U j}
      smul_mem' := fun g y hy ↦ by
        have h₁ : f (g • y) = g • f y := f.map_smul' g y
        exact (congrArg (· ∈ U j) h₁).mpr ((U j).smul_mem g hy) }
  refine ⟨r, V, H, fun j ↦ (hU j).preimage f.continuous, fun y ↦ hcov (f y), hH, fun j ↦ ?_⟩
  obtain ⟨g⟩ := hmap j
  exact ⟨{
    toFun := fun y ↦ g ⟨f y.1, y.2⟩
    continuous_toFun := g.continuous.comp
      (Continuous.subtype_mk (f.continuous.comp continuous_subtype_val) _)
    map_smul' := fun a y ↦ (congrArg g (Subtype.ext (f.map_smul' a y.1))).trans
      (g.map_smul' a ⟨f y.1, y.2⟩) }⟩

variable [ContinuousConstSMul (Cg p) X]

/-- The restriction `H_G^*(X, A; K) → H_G^*(X^G, A^G; K)`. -/
abbrev pairRestriction : BorelTotal p A →ₗ[ZMod p] BorelTotal p (fixedPart p A) :=
  pairPull p (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) X)) fun _ h ↦ h

variable {p A} {t : Coh p 2}

/-- **The localization theorem for pairs**: if the restrictions to the fixed point sets of `X` and
of `A` are isomorphisms after inverting `t`, then so is the restriction
`H_G^*(X, A; K) → H_G^*(X^G, A^G; K)`. -/
theorem endLocalIso_fixedPair
    (hX : IsBorelLocalIso (Fp p) {a | BorelClass.Powers ⟨2, t⟩ a}
      (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) X)))
    (hA : IsBorelLocalIso (Fp p) {a | BorelClass.Powers ⟨2, t⟩ a}
      (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) A))) :
    EndLocalIso (classAction p A (cohomologyOf 2 t))
      (classAction p (fixedPart p A) (cohomologyOf 2 t)) (pairRestriction p A) := by
  let c : CohomologyRing (ZMod p) (BG p) := cohomologyOf 2 t
  let φ : EquivariantMap (Cg p) (fixedPart p A) A :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      continuous_toFun := by fun_prop
      map_smul' := fun _ _ ↦ rfl }
  have HA : EndLocalIso (absoluteAction p A c) (absoluteAction p (fixedPart p A) c)
      (borelPull p φ).toLinearMap := by
    have h := (endLocalIso_of_isBorelLocalIso hA).comp_bijective
      (S := absoluteAction p (fixedPart p A) c) (e := (borelPull p (fixedPartMap p A)).toLinearMap)
      (borelPull_absoluteAction p _ _) (bijective_borelPull p (fixedPartMap p A)
        (fixedPartInv p A) (fun _ ↦ rfl) fun _ ↦ rfl)
    have e : (borelPull p (fixedPartMap p A)).toLinearMap ∘ₗ
        (borelPull p (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) A))).toLinearMap =
          (borelPull p φ).toLinearMap :=
      LinearMap.ext fun x ↦ borelPull_comp p _ (fixedPartMap p A) φ (fun _ ↦ rfl) x
    rwa [e] at h
  have HX := endLocalIso_of_isBorelLocalIso hX
  let ι := Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) X)
  let F : borelPair (fixedPart p A) ⟶ borelPair A := borelPairMap p ι fun _ h ↦ h
  have e₀ : pairBase p A c = cohomologyOf 2 (cohomologyMap (projPair p A) 2 t) :=
    cohomologyRingMap_of _ 2 t
  have e₁ : cohomologyRingMap (TopPair.Hom.fst F) (pairBase p A c) = pairBase p (fixedPart p A) c :=
    borelPull_baseMap p ι c
  have e₂ : cohomologyRingMap (borelPair A).map (pairBase p A c) = baseMap p A c :=
    borelPull_baseMap p (Volovikov.subMulActionIncl A) c
  have e₃ : cohomologyRingMap (borelPair (fixedPart p A)).map (pairBase p (fixedPart p A) c) =
      baseMap p (fixedPart p A) c :=
    borelPull_baseMap p (Volovikov.subMulActionIncl (fixedPart p A)) c
  have h := endLocalIso_map F even_two (cohomologyMap (projPair p A) 2 t)
    (by rw [← e₀, e₁]; exact HX) (by rw [← e₀, e₁, e₂, e₃]; exact HA)
  rw [← e₀, e₁] at h
  exact h

end Fixed

/-- **The hypotheses for a pair**: if `X` is Hausdorff, the fixed point sets of `X` and of `A` are
taut and the complement of `X^G` is of finite type, then the restrictions to the fixed point sets of
`X` and of `A` are isomorphisms after inverting `t`. -/
theorem isBorelLocalIso_pair {t : Coh p 2} {X : Type} [TopologicalSpace X] [T2Space X]
    [MulAction (Cg p) X] [ContinuousConstSMul (Cg p) X] (A : SubMulAction (Cg p) X)
    (hX : IsBorelTaut (Fp p) (fixedSetSubMulAction (Cg p) X))
    (hA : IsBorelTaut (Fp p) (fixedSetSubMulAction (Cg p) A))
    (hfin : IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a}
      (subMulActionCompl (fixedSetSubMulAction (Cg p) X))) :
    IsBorelLocalIso (Fp p) {a | BorelClass.Powers ⟨2, t⟩ a}
        (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) X)) ∧
      IsBorelLocalIso (Fp p) {a | BorelClass.Powers ⟨2, t⟩ a}
        (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) A)) :=
  ⟨borelLocalization_fixedPoints_zmod p (Fp p) hX hfin,
    borelLocalization_fixedPoints_zmod p (Fp p) hA
      (isFiniteSType_of_map (complementMap p A) hfin)⟩

end CyclicPairs

end TopComb
