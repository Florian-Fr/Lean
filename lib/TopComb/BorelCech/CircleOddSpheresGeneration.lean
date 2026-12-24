module

public import TopComb.BorelCech.CircleLocalization
public import TopComb.Cech.OddSphereProducts

/-!
# Generators of the equivariant cohomology of circle actions

* `TopComb.BorelCech.ringClass`: a class of `Ȟⁿ(E ×_G X; R)` as an element of the cohomology ring
  of `E ×_G X`, with its compatibility with maps, products and the action of `H^*(BG; R)`;
* `TopComb.BorelCech.circle_induction`: if every class of `Ȟⁿ(X)` lifts to a class of `Ȟⁿ_G(X)`,
  `G = S¹`, with a property that is preserved by sums and by the product with `t`, then all classes
  of `Ȟⁿ_G(X)` have this property;
* `TopComb.BorelCech.exists_isOddSphereProduct`: a cohomology product of odd-dimensional spheres
  from a nonzero product of sums of the elements `c · θ(b)`, `c` central and `b` a class of odd
  degree.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.JoinStages TopComb.GysinModules
  DirectSum

universe u v

namespace TopComb.BorelCech

section RingClass

variable {G : Type*} [Group G] {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
  [MulAction G E] [MulAction G X] {R : Type v} [CommRing R]

/-- **The element of the cohomology ring** of `E ×_G X` given by a class of `Ȟⁿ(E ×_G X; R)`. -/
def ringClass (n : ℕ) : cohomologyOver G E X ∅ (Smith.fieldCoeff.{v, 0} R) n →ₗ[R]
    Cech.CohomologyRing R (AssocSpace G E X) :=
  DirectSum.lof R ℕ (Cech.CohomologyGroup R (AssocSpace G E X)) n ∘ₗ
    (Cech.cohomologyMap (G := PUnit.{1}) .rel (Smith.fieldCoeff.{v, 0} R) n continuous_id
      (fun _ _ => rfl) (empty_subset _)).hom

/-- The ring element of a cup product. -/
theorem ringClass_cup {p q n : ℕ} (h : p + q = n)
    (x : cohomologyOver G E X ∅ (Smith.fieldCoeff.{v, 0} R) p)
    (y : cohomologyOver G E X ∅ (Smith.fieldCoeff.{v, 0} R) q) :
    ringClass n (cup (Smith.smulPairing R _) (empty_subset (∅ ∪ ∅)) h x y) =
      ringClass p x * ringClass q y :=
  (congrArg _ (Cech.cohomologyMap_cup continuous_id (fun _ _ => rfl) _ _ _ _ _ _ h x y)).trans
    (of_mul_of_eq h _ _).symm

/-- The ring element of `a · x`, `a` a class of the base. -/
theorem ringClass_act {p q n : ℕ} (h : p + q = n) (a : pointCohomology G E R p)
    (x : cohomologyOver G E X ∅ (Smith.fieldCoeff.{v, 0} R) q) :
    ringClass n (act h a x) = ringClass p ((fromPoint G E R X p).hom a) * ringClass q x :=
  ringClass_cup h _ x

variable {H : Type*} [Group H] {E' Y : Type} [TopologicalSpace E'] [TopologicalSpace Y]
  [MulAction H E'] [MulAction H Y]

/-- The ring elements and the ring map of a map of associated spaces. -/
theorem cohomologyRingMap_ringClass {φ : G →* H} {i : C(E, E')} {f : C(X, Y)}
    (hi : ∀ g x, i (g • x) = φ g • i x) (hf : ∀ g x, f (g • x) = φ g • f x) {n : ℕ}
    (y : cohomologyOver H E' Y ∅ (Smith.fieldCoeff.{v, 0} R) n) :
    Cech.cohomologyRingMap (assocMap φ i f hi hf).continuous (ringClass n y) =
      ringClass n ((mapOver φ i f hi hf (empty_subset _) _ n).hom y) := by
  refine (Cech.cohomologyRingMap_of _ n _).trans (congrArg _ ?_)
  refine (cohomologyMap_cohomologyMap_apply _ n (assocMap φ i f hi hf).continuous continuous_id
    (assocMap φ i f hi hf).continuous (fun _ => rfl) _ _ (empty_subset _) y).trans ?_
  exact (cohomologyMap_cohomologyMap_apply _ n continuous_id (assocMap φ i f hi hf).continuous
    (assocMap φ i f hi hf).continuous (fun _ => rfl) _ _ (empty_subset _) y).symm

/-- The ring elements and the restriction to the fibre. -/
theorem cohomologyRingMap_fibreIncl (e : E) {n : ℕ}
    (x : cohomologyOver G E X ∅ (Smith.fieldCoeff.{v, 0} R) n) :
    Cech.cohomologyRingMap (fibreIncl G X e).continuous (ringClass n x) =
      DirectSum.of (Cech.CohomologyGroup R X) n ((fibreMapOver e ∅ _ n).hom x) := by
  refine (Cech.cohomologyRingMap_of _ n _).trans (congrArg _ ?_)
  exact cohomologyMap_cohomologyMap_apply _ n (fibreIncl G X e).continuous continuous_id
    (fibreIncl G X e).continuous (fun _ => rfl) _ _ (empty_subset _) x

/-- The ring elements of the classes of the fibre, for a trivial action. -/
theorem ringClass_fromFibre {G : Type} [Group G] {E X : Type} [TopologicalSpace E]
    [TopologicalSpace X] [MulAction G E] [MulAction G X] {R : Type v} [CommRing R]
    (hG : ∀ (g : G) (x : X), g • x = x) {n : ℕ}
    (b : Cech.CohomologyGroup R X n) : ringClass n ((fromFibre E hG ∅ _ n).hom b) =
      Cech.cohomologyRingMap (trivialProj (G := G) E hG).continuous
        (DirectSum.of (Cech.CohomologyGroup R X) n b) := by
  rw [Cech.cohomologyRingMap_of]
  refine congrArg (DirectSum.lof R ℕ (Cech.CohomologyGroup R (AssocSpace G E X)) n) ?_
  exact cohomologyMap_cohomologyMap_apply (Smith.fieldCoeff.{v, 0} R) n continuous_id
    (trivialProj (G := G) E hG).continuous (trivialProj (G := G) E hG).continuous (fun _ => rfl)
    (empty_subset _) (orbitSet_subset_preimage_trivialProj hG ∅) (empty_subset _) b

/-- The ring element of a class determines the class. -/
theorem injective_ringClass (n : ℕ) :
    Function.Injective (ringClass (G := G) (E := E) (X := X) (R := R) n) :=
  (DirectSum.of_injective n).comp (bijective_cohomologyMap_id_of_eq orbitSet_empty.symm _).1

/-- A map that is injective in every degree is injective on the cohomology rings. -/
theorem injective_cohomologyRingMap {S T : Type u} [TopologicalSpace S] [TopologicalSpace T]
    {R : Type v} [CommRing R] {f : S → T} (hf : Continuous f)
    (h : ∀ n, Function.Injective (Cech.groupMap (R := R) hf n)) :
    Function.Injective (Cech.cohomologyRingMap (R := R) hf) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => DFinsupp.ext fun n => h n ?_
  rw [← Cech.cohomologyRingMap_apply, hx]
  exact (map_zero _).symm

/-- The ring map of a map of associated spaces is injective if the maps in the cohomology of the
associated spaces are. -/
theorem injective_cohomologyRingMap_assocMap {φ : G →* H} {i : C(E, E')} {f : C(X, Y)}
    (hi : ∀ g x, i (g • x) = φ g • i x) (hf : ∀ g x, f (g • x) = φ g • f x)
    (h : ∀ n, Function.Injective (mapOver φ i f hi hf (empty_subset (f ⁻¹' ∅))
      (Smith.fieldCoeff.{v, 0} R) n).hom) :
    Function.Injective (Cech.cohomologyRingMap (R := R) (assocMap φ i f hi hf).continuous) := by
  refine injective_cohomologyRingMap _ fun n => (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨y, rfl⟩ := (bijective_cohomologyMap_id_of_eq (R := R)
    (M := Smith.fieldCoeff.{v, 0} R) (n := n) (orbitSet_empty (G := H) (E := E') (X := Y)).symm
      (empty_subset _)).2 x
  have h₁ := cohomologyRingMap_ringClass (R := R) hi hf y
  have h₂ : ringClass n ((mapOver φ i f hi hf (empty_subset _) _ n).hom y) = 0 := by
    rw [← h₁]
    refine (Cech.cohomologyRingMap_of _ n _).trans ?_
    exact (congrArg _ hx).trans (map_zero _)
  rw [(injective_iff_map_eq_zero _).1 (h n) y ((map_eq_zero_iff _ (injective_ringClass n)).1 h₂),
    map_zero]

/-- **Lifts of the generators have nonzero product**: let the classes `aᵢ ∈ Ȟ^{nᵢ}(X; R)` be
exterior generators of the cohomology ring of `X`. If the class `αᵢ` of `E ×_G X` restricts to `aᵢ`
on the fibre, then `α₁ ⋯ α_k ≠ 0`. -/
theorem prod_ringClass_ne_zero [Nontrivial R] {k : ℕ} {n : Fin k → ℕ}
    {a : ∀ i, Cech.CohomologyGroup R X (n i)}
    (ha : IsAnticommuting fun i => DirectSum.of (Cech.CohomologyGroup R X) (n i) (a i))
    (hb : Function.Bijective (exteriorMap R ha)) (e : E)
    {α : ∀ i, cohomologyOver G E X ∅ (Smith.fieldCoeff.{v, 0} R) (n i)}
    (hα : ∀ i, (fibreMapOver (G := G) e (∅ : Set X) _ (n i)).hom (α i) = a i) :
    (List.ofFn fun i => ringClass (n i) (α i)).prod ≠ 0 := by
  refine fun h => (extBasis R k).ne_zero Finset.univ (hb.1 ?_)
  rw [exteriorMap_extBasis_univ, map_zero]
  have h₁ := congrArg (Cech.cohomologyRingMap (fibreIncl G X e).continuous) h
  rw [map_list_prod, List.map_ofFn, map_zero] at h₁
  rw [← h₁]
  refine congrArg (fun f => (List.ofFn f).prod) (funext fun i => ?_)
  rw [← hα i]
  exact (cohomologyRingMap_fibreIncl e (α i)).symm

/-- **Lifts of generators**: let `Ȟ^*(X; R)` be the cohomology ring of a
product of spheres of dimensions `nᵢ`, and let the restriction to the fibre
`Ȟ^*(E ×_G X; R) → Ȟ^*(X; R)` be onto. Then there are classes `αᵢ` of `E ×_G X` of degrees `nᵢ` with
`α₁ ⋯ α_k ≠ 0`. -/
theorem exists_lifts_prod_ne_zero [Nontrivial R] {k : ℕ} {n : Fin k → ℕ}
    (hX : IsOddSphereProduct R X n) (e : E) (hT : ∀ m, Function.Surjective
      (fibreMapOver (G := G) e (∅ : Set X) (Smith.fieldCoeff.{v, 0} R) m).hom) :
    ∃ α : ∀ i, cohomologyOver G E X ∅ (Smith.fieldCoeff.{v, 0} R) (n i),
      (List.ofFn fun i => ringClass (n i) (α i)).prod ≠ 0 := by
  obtain ⟨a, ha, hb⟩ := isOddSphereProduct_iff.1 hX
  choose α hα using fun i => hT (n i) (a i)
  exact ⟨α, prod_ringClass_ne_zero ha hb e hα⟩

end RingClass

section Span

variable {R : Type v} [CommRing R] {Y : Type u} [TopologicalSpace Y] {S : Type*} [Ring S]

/-- **The sums of the elements** `c · θ(b)`, where `c` is central and `b` is a class of `Y` of a
degree `r ≤ n` with `r ≡ n` modulo `2`. -/
def classSpan (θ : Cech.CohomologyRing R Y →+* S) (n : ℕ) : AddSubmonoid S :=
  AddSubmonoid.closure {z | ∃ c y, (∀ a, c * a = a * c) ∧
    y ∈ {y | ∃ (r : ℕ) (b : Cech.CohomologyGroup R Y r), r ≤ n ∧ r % 2 = n % 2 ∧
      y = θ (DirectSum.of (Cech.CohomologyGroup R Y) r b)} ∧ z = c * y}

theorem mem_classSpan (θ : Cech.CohomologyRing R Y →+* S) {n : ℕ}
    (b : Cech.CohomologyGroup R Y n) :
    θ (DirectSum.of (Cech.CohomologyGroup R Y) n b) ∈ classSpan θ n :=
  AddSubmonoid.subset_closure ⟨1, _, fun a => by rw [one_mul, mul_one], ⟨n, b, le_rfl, rfl, rfl⟩,
    (one_mul _).symm⟩

/-- Products with central elements raise the degree bound by `2`. -/
theorem mul_mem_classSpan (θ : Cech.CohomologyRing R Y →+* S) {n m : ℕ} (h : 2 + n = m) {c x : S}
    (hc : ∀ a, c * a = a * c) (hx : x ∈ classSpan θ n) : c * x ∈ classSpan θ m := by
  induction hx using AddSubmonoid.closure_induction with
  | zero => rw [mul_zero]; exact AddSubmonoid.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact AddSubmonoid.add_mem _ hx hy
  | mem x hx =>
    obtain ⟨d, y, hd, ⟨r, b, hr, hr', rfl⟩, rfl⟩ := hx
    refine AddSubmonoid.subset_closure ⟨c * d, _, fun a => ?_, ⟨r, b, by omega, by omega, rfl⟩,
      (mul_assoc _ _ _).symm⟩
    rw [mul_assoc, hd, ← mul_assoc, hc, mul_assoc]

/-- **Cohomology products of spheres from a nonzero product** (Bredon, *Introduction to Compact
Transformation Groups*, pp. 423–424). Let `θ` be a homomorphism from the cohomology ring of `Y` over
a field to a ring, and let `x₁, …, x_k` be sums of elements `c · θ(b)`, where `c` is central and
`b` is a class of odd degree `≤ nᵢ`. If `x₁ ⋯ x_k ≠ 0`, the squares of the classes of odd degree
of `Y` are zero, and the total rank of `Ȟ^*(Y)` is at most `2ᵏ`, then `Ȟ^*(Y)` is the cohomology
ring of a product of spheres of odd dimensions `rᵢ ≤ nᵢ`. -/
theorem exists_isOddSphereProduct {K : Type v} [Field K] (θ : Cech.CohomologyRing K Y →+* S)
    {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i, Odd (n i)) (x : Fin k → S)
    (hx : ∀ i, x i ∈ classSpan θ (n i)) (h : (List.ofFn x).prod ≠ 0)
    (hsq : ∀ r, Odd r → ∀ b : Cech.CohomologyGroup K Y r,
      (DirectSum.of (Cech.CohomologyGroup K Y) r b * DirectSum.of (Cech.CohomologyGroup K Y) r b :
        Cech.CohomologyRing K Y) = 0)
    (hr : ∑' j, rankENat K (Cech.CohomologyGroup K Y j) ≤ ((2 ^ k : ℕ) : ℕ∞)) :
    ∃ r : Fin k → ℕ, (∀ i, r i ≤ n i ∧ Odd (r i)) ∧ IsOddSphereProduct K Y r := by
  obtain ⟨y, hy, hy'⟩ := exists_prod_ne_zero _ x hx h
  choose r b hrn hr2 hb using hy
  have hodd : ∀ i, Odd (r i) := fun i => Nat.odd_iff.2 ((hr2 i).trans (Nat.odd_iff.1 (hn i)))
  refine ⟨r, fun i => ⟨hrn i, hodd i⟩, isOddSphereProduct_of_prod_ne_zero hodd b
    (fun i => hsq _ (hodd i) _) (fun h0 => hy' ?_) hr⟩
  have h₁ := congrArg θ h0
  rw [map_list_prod, List.map_ofFn, map_zero] at h₁
  rw [← h₁]
  exact congrArg (fun f => (List.ofFn f).prod) (funext hb)

end Span

section Induction

variable {X : Type} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X] [T2Space X]
  [ParacompactSpace X] {A : SubMulAction Circle X} {R : Type v} [CommRing R]

/-- **Induction over the classes of a circle action**: let every class of `Ȟⁿ(X, A; M)` be the
restriction of a class of `Ȟⁿ_G(X, A; M)` with the property `P`, and let `P` be preserved by sums
and by the product with `t ∈ H²(BS¹)`. Then all classes of `Ȟⁿ_G(X, A; M)` have the property. -/
theorem circle_induction (hA : IsClosed (A : Set X)) (M : ModuleCat.{v} R)
    (P : ∀ n, cohomology Circle X (A : Set X) M n → Prop)
    (add : ∀ n x y, P n x → P n y → P n (x + y))
    (lift : ∀ n b, ∃ y, (fibreMap (G := Circle) (A : Set X) M n).hom y = b ∧ P n y)
    (mul : ∀ n m (h : 2 + n = m) x, P n x → P m (act h (circleClass R) x)) (n : ℕ)
    (x : cohomology Circle X (A : Set X) M n) : P n x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨y, hy, hP⟩ := lift n ((fibreMap (G := Circle) (A : Set X) M n).hom x)
    have h₀ : (fibreMap (G := Circle) (A : Set X) M n).hom (x - y) = 0 := by
      rw [map_sub, hy, sub_self]
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have h₁ := (injective_iff_map_eq_zero _).1
        ((isGysinSequence_circle hA M).injective_π n hn) _ h₀
      rwa [sub_eq_zero.1 h₁]
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
      obtain ⟨z, hz⟩ := ((isGysinSequence_circle hA M).exact_t_π rfl _).1 h₀
      rw [← sub_add_cancel x y, ← hz]
      exact add _ _ _ (mul i _ rfl z (ih i (by omega) z)) hP

end Induction

end TopComb.BorelCech
