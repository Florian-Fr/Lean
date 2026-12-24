module

public import TopComb.ClassifyingSpaces.FiniteSkeleta.CyclicPairLocalization

/-!
# Isomorphisms after inverting an operator of degree two on graded modules

Let `V` be a graded module with an operator `T : Vⁿ → Vⁿ⁺²`. We pass to the product `∏ Vⁿ` with the
induced endomorphism and compare the notion of an isomorphism after inverting an endomorphism
(`TopComb.EndLocalIso`) with elementwise statements in the single degrees.

* `TopComb.PeriodicExtensions.shiftEnd`: the endomorphism of the product;
* `TopComb.PeriodicExtensions.shiftIter`: the iterates `Vⁿ → Vⁿ⁺²ʳ`;
* `TopComb.PeriodicExtensions.endLocalIso_degreeMap`: the passage from single degrees to the
  product;
* `TopComb.PeriodicExtensions.localIso_high_degree`: if the operator is bijective in high degrees,
  a local isomorphism is bijective in these degrees.
-/

@[expose] public section

noncomputable section

namespace TopComb.PeriodicExtensions

variable {K : Type*} [CommRing K] {V W : ℕ → Type*} [∀ n, AddCommGroup (V n)]
  [∀ n, Module K (V n)] [∀ n, AddCommGroup (W n)] [∀ n, Module K (W n)]

/-- The endomorphism of `∏ Vⁿ` given by an operator of degree two. -/
def shiftEnd (T : ∀ n, V n →ₗ[K] V (n + 2)) : Module.End K (∀ n, V n) where
  toFun x n := match n with
    | 0 => 0
    | 1 => 0
    | n + 2 => T n (x n)
  map_add' x y := funext fun n ↦ match n with
    | 0 => (add_zero _).symm
    | 1 => (add_zero _).symm
    | n + 2 => map_add (T n) (x n) (y n)
  map_smul' c x := funext fun n ↦ match n with
    | 0 => (smul_zero c).symm
    | 1 => (smul_zero c).symm
    | n + 2 => map_smul (T n) c (x n)

/-- The map of the products given by an operator of degree one. -/
def degreeOneMap (d : ∀ n, V n →ₗ[K] W (n + 1)) : (∀ n, V n) →ₗ[K] ∀ n, W n where
  toFun x n := match n with
    | 0 => 0
    | n + 1 => d n (x n)
  map_add' x y := funext fun n ↦ match n with
    | 0 => (add_zero _).symm
    | n + 1 => map_add (d n) (x n) (y n)
  map_smul' c x := funext fun n ↦ match n with
    | 0 => (smul_zero c).symm
    | n + 1 => map_smul (d n) c (x n)

/-- The map of the products given by maps in all degrees. -/
def degreeMap (f : ∀ n, V n →ₗ[K] W n) : (∀ n, V n) →ₗ[K] ∀ n, W n where
  toFun x n := f n (x n)
  map_add' x y := funext fun n ↦ map_add (f n) (x n) (y n)
  map_smul' c x := funext fun n ↦ map_smul (f n) c (x n)

/-- The iterates `Tʳ : Vⁿ → Vⁿ⁺²ʳ` of an operator of degree two. -/
def shiftIter (T : ∀ n, V n →ₗ[K] V (n + 2)) (n : ℕ) : ∀ r : ℕ, V n →ₗ[K] V (n + 2 * r)
  | 0 => LinearMap.id
  | r + 1 => T (n + 2 * r) ∘ₗ shiftIter T n r

variable {T : ∀ n, V n →ₗ[K] V (n + 2)} {T' : ∀ n, W n →ₗ[K] W (n + 2)}

/-- The components of the powers of the endomorphism in high degrees. -/
theorem shiftEnd_pow_apply (x : ∀ n, V n) (n r : ℕ) :
    (shiftEnd T ^ r) x (n + 2 * r) = shiftIter T n r (x n) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ']
    exact congrArg (T (n + 2 * r)) ih

/-- The components of the powers of the endomorphism in low degrees vanish. -/
theorem shiftEnd_pow_eq_zero (x : ∀ n, V n) (r : ℕ) :
    ∀ k < 2 * r, (shiftEnd T ^ r) x k = 0 := by
  induction r with
  | zero => exact fun k hk ↦ absurd hk (by omega)
  | succ r ih =>
    intro k hk
    rw [pow_succ']
    match k with
    | 0 => rfl
    | 1 => rfl
    | k + 2 => exact (congrArg (T k) (ih k (by omega))).trans (map_zero _)

/-- The iterates are compatible with maps that commute with the operators. -/
theorem map_shiftIter {f : ∀ n, V n →ₗ[K] W n} (h : ∀ n x, f (n + 2) (T n x) = T' n (f n x))
    (n r : ℕ) (x : V n) : f (n + 2 * r) (shiftIter T n r x) = shiftIter T' n r (f n x) := by
  induction r with
  | zero => rfl
  | succ r ih => exact (h _ _).trans (congrArg (T' _) ih)

/-- If the operator is surjective from degree `n` on, then so are its iterates. -/
theorem surjective_shiftIter {n : ℕ} (h : ∀ k, n ≤ k → Function.Surjective (T k)) (r : ℕ) :
    Function.Surjective (shiftIter T n r) := by
  induction r with
  | zero => exact Function.surjective_id
  | succ r ih => exact (h _ (by omega)).comp ih

/-- If the operator is injective from degree `n` on, then so are its iterates. -/
theorem injective_shiftIter {n : ℕ} (h : ∀ k, n ≤ k → Function.Injective (T k)) (r : ℕ) :
    Function.Injective (shiftIter T n r) := by
  induction r with
  | zero => exact Function.injective_id
  | succ r ih => exact (h _ (by omega)).comp ih

/-- Maps in all degrees whose kernels and cokernels are annihilated by the `r`-th iterates give an
isomorphism of the products after inverting the endomorphisms. -/
theorem endLocalIso_degreeMap {f : ∀ n, V n →ₗ[K] W n} (r : ℕ)
    (h₁ : ∀ n x, f n x = 0 → shiftIter T n r x = 0)
    (h₂ : ∀ n y, ∃ x, f (n + 2 * r) x = shiftIter T' n r y) :
    EndLocalIso (shiftEnd T) (shiftEnd T') (degreeMap f) := by
  refine ⟨fun x hx ↦ ⟨r, funext fun k ↦ ?_⟩, fun y ↦ ⟨r, ?_⟩⟩
  · by_cases hk : k < 2 * r
    · exact shiftEnd_pow_eq_zero x r k hk
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hk)
      exact (shiftEnd_pow_apply x n r).trans (h₁ n _ (congrFun hx n))
  · have h (k : ℕ) : ∃ x, f k x = (shiftEnd T' ^ r) y k := by
      by_cases hk : k < 2 * r
      · exact ⟨0, (map_zero _).trans (shiftEnd_pow_eq_zero y r k hk).symm⟩
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hk)
        obtain ⟨x, hx⟩ := h₂ n (y n)
        exact ⟨x, hx.trans (shiftEnd_pow_apply y n r).symm⟩
    choose x hx using h
    exact ⟨x, funext hx⟩

/-- **High degrees.** Let `f` be an isomorphism after inverting the operators. In a degree `n` from
which on the operator `T` is injective, `f` is injective; if from degree `n` on `T` is surjective
and `T'` is injective, then `f` is surjective in degree `n`. -/
theorem localIso_high_degree {f : ∀ n, V n →ₗ[K] W n}
    (hf : ∀ n x, f (n + 2) (T n x) = T' n (f n x))
    (h : EndLocalIso (shiftEnd T) (shiftEnd T') (degreeMap f)) (n : ℕ) :
    ((∀ k, n ≤ k → Function.Injective (T k)) → Function.Injective (f n)) ∧
      ((∀ k, n ≤ k → Function.Surjective (T k)) → (∀ k, n ≤ k → Function.Injective (T' k)) →
        Function.Surjective (f n)) := by
  classical
  refine ⟨fun hT ↦ (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun hT hT' y ↦ ?_⟩
  · obtain ⟨r, hr⟩ := h.1 (Pi.single n x) (funext fun k ↦ by
      by_cases hk : k = n
      · subst hk
        exact (congrArg (f k) (Pi.single_eq_same k x)).trans hx
      · exact (congrArg (f k) (Pi.single_eq_of_ne hk x)).trans (map_zero _))
    refine injective_shiftIter hT r ?_
    rw [map_zero]
    have h₁ := (shiftEnd_pow_apply (T := T) (Pi.single n x) n r).symm.trans (congrFun hr _)
    rwa [Pi.single_eq_same] at h₁
  · obtain ⟨r, x, hx⟩ := h.2 (Pi.single n y)
    have h₁ : f (n + 2 * r) (x (n + 2 * r)) = shiftIter T' n r y := by
      have h₂ := (congrFun hx (n + 2 * r)).trans (shiftEnd_pow_apply (Pi.single n y) n r)
      rwa [Pi.single_eq_same] at h₂
    obtain ⟨z, hz⟩ := surjective_shiftIter hT r (x (n + 2 * r))
    refine ⟨z, injective_shiftIter hT' r ?_⟩
    rw [← map_shiftIter hf, hz, h₁]

/-- An isomorphism after inverting the operators can be transported along isomorphisms. -/
theorem endLocalIso_of_square {V' W' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup W']
    [Module K W'] {V₀ W₀ : Type*} [AddCommGroup V₀] [Module K V₀] [AddCommGroup W₀] [Module K W₀]
    {S : Module.End K V'} {S' : Module.End K W'} {S₀ : Module.End K V₀} {S₀' : Module.End K W₀}
    {f : V' →ₗ[K] W'} {g : V₀ →ₗ[K] W₀} {a : V' →ₗ[K] V₀} {b : W' →ₗ[K] W₀}
    (ha : Function.Bijective a) (hb : Function.Bijective b)
    (hS : ∀ x, a (S x) = S₀ (a x)) (hS' : ∀ y, b (S' y) = S₀' (b y))
    (h : ∀ x, g (a x) = b (f x)) (hg : EndLocalIso S₀ S₀' g) : EndLocalIso S S' f := by
  refine ⟨fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨r, hr⟩ := hg.1 (a x) (by rw [h, hx, map_zero])
    exact ⟨r, ha.1 (by rw [map_end_pow hS, hr, map_zero])⟩
  · obtain ⟨r, x, hx⟩ := hg.2 (b y)
    obtain ⟨x, rfl⟩ := ha.2 x
    exact ⟨r, x, hb.1 (by rw [← h, hx, map_end_pow hS'])⟩

/-- A bijection in all degrees gives a bijection of the products. -/
theorem bijective_degreeMap {f : ∀ n, V n →ₗ[K] W n} (h : ∀ n, Function.Bijective (f n)) :
    Function.Bijective (degreeMap f) :=
  ⟨fun _ _ hxy ↦ funext fun n ↦ (h n).1 (congrFun hxy n), fun y ↦
    ⟨fun n ↦ ((h n).2 (y n)).choose, funext fun n ↦ ((h n).2 (y n)).choose_spec⟩⟩

end TopComb.PeriodicExtensions
