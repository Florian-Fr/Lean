module

public import TopComb.GysinModules.Freeness

/-!
# Duality for Gysin sequences with products

Let `H_G^*(X)`, `H_G^*(X, A)` be the equivariant cohomology of a space and of a pair, with the Gysin
sequences of degree `d` to `H^*(X)`, `H^*(X, A)`, over a field. This file contains the algebra of
the duality theorem of Bredon, *Introduction to Compact Transformation Groups*, Section VII.6
(pp. 400–405). The data are a `GysinPairing`: two Gysin sequences `(B, B̄)`, `(H, H̄)` and products
`Bⁱ × Hʲ → Hⁱ⁺ʲ`, `B̄ⁱ × H̄ʲ → H̄ⁱ⁺ʲ` that are compatible with the maps `π` and with `t`.

* `GysinPairing.IsDuality n`: the product `B̄ⁱ × H̄ⁿ⁻ⁱ → H̄ⁿ ≅ K` is nondegenerate.
* `GysinPairing.surjective_of_isDuality`: Lemma VII.6.2, for `d ≥ 2`: if `π : B → B̄` is onto, then
  `π : H → H̄` is onto.
* `GysinPairing.exists_mul_ne_zero`: the algebraic part of Lemma VII.6.3.

Let `Q` be a second such object with multiplicative sections `ι` of the maps `π`
(`GysinPairing.Section`), the model being a space with trivial action, and `f : P → Q` a map
(`GysinPairing.Hom`) that is bijective in the degrees `> n`, the model being the restriction to the
fixed point set. A *socle class* of `Q` (`GysinPairing.IsSocleClass`) is a class of `H̄` that is
killed by the elements of positive degree and on which `B̄⁰` acts by a given function `χ`.

* `GysinPairing.exists_eq_add_mul`: the degree `r` of a socle class that is not zero satisfies
  `r ≡ n` modulo `d`.
* `GysinPairing.socleClass_eq_zero_of_ne`, `GysinPairing.socleClass_eq_smul`: two socle classes that
  are not zero have the same degree and are proportional.
* `GysinPairing.exists_mulF_ne_zero`: a class of `B̄` of `Q` that is not zero has a product with a
  class of `H̄` that is not zero.
* `GysinPairing.surjective_top`: the map `H̄ⁿ → H̄ⁿ` of `f` is onto.
-/

@[expose] public section

noncomputable section

namespace TopComb.GysinModules

open Function Finset

/-- **Gysin sequences with products**: Gysin sequences of degree `d` for `(B, B̄)` and `(H, H̄)` and
products `B × H → H`, `B̄ × H̄ → H̄` that are compatible with `π` and `t`. In the applications `B`,
`H` are the equivariant cohomology of a space and of a pair, and `B̄`, `H̄` their cohomology. -/
structure GysinPairing (K : Type*) [Field K] (d : ℕ) (B H Bf Hf : ℕ → Type*)
    [∀ n, AddCommGroup (B n)] [∀ n, Module K (B n)] [∀ n, AddCommGroup (H n)] [∀ n, Module K (H n)]
    [∀ n, AddCommGroup (Bf n)] [∀ n, Module K (Bf n)] [∀ n, AddCommGroup (Hf n)]
    [∀ n, Module K (Hf n)] where
  /-- The map `t` of `B`. -/
  tB : ∀ i n, d + i = n → B i →ₗ[K] B n
  /-- The map `π` of `B`. -/
  πB : ∀ n, B n →ₗ[K] Bf n
  /-- The map `δ` of `B`. -/
  δB : ∀ n i, d + i = n + 1 → Bf n →ₗ[K] B i
  /-- The Gysin sequence of `B`. -/
  gysinB : IsGysinSequence d tB πB δB
  /-- The map `t` of `H`. -/
  tH : ∀ i n, d + i = n → H i →ₗ[K] H n
  /-- The map `π` of `H`. -/
  πH : ∀ n, H n →ₗ[K] Hf n
  /-- The map `δ` of `H`. -/
  δH : ∀ n i, d + i = n + 1 → Hf n →ₗ[K] H i
  /-- The Gysin sequence of `H`. -/
  gysinH : IsGysinSequence d tH πH δH
  /-- The product `B × H → H`. -/
  mul : ∀ {i j n}, i + j = n → B i →ₗ[K] H j →ₗ[K] H n
  /-- The product `B̄ × H̄ → H̄`. -/
  mulF : ∀ {i j n}, i + j = n → Bf i →ₗ[K] Hf j →ₗ[K] Hf n
  /-- The maps `π` are multiplicative. -/
  π_mul : ∀ {i j n} (h : i + j = n) b z, πH n (mul h b z) = mulF h (πB i b) (πH j z)
  /-- The product is linear over `t` in the first factor. -/
  t_mul : ∀ {i i' j n n'} (h : d + i = i') (h₁ : i' + j = n') (h₂ : i + j = n) (h₃ : d + n = n')
    b z, mul h₁ (tB i i' h b) z = tH n n' h₃ (mul h₂ b z)
  /-- The product is linear over `t` in the second factor. -/
  mul_t : ∀ {i j j' n n'} (h : d + j = j') (h₁ : i + j' = n') (h₂ : i + j = n) (h₃ : d + n = n')
    b z, mul h₁ b (tH j j' h z) = tH n n' h₃ (mul h₂ b z)

namespace GysinPairing

variable {K : Type*} [Field K] {d : ℕ} {B H Bf Hf : ℕ → Type*}
  [∀ n, AddCommGroup (B n)] [∀ n, Module K (B n)] [∀ n, AddCommGroup (H n)] [∀ n, Module K (H n)]
  [∀ n, AddCommGroup (Bf n)] [∀ n, Module K (Bf n)] [∀ n, AddCommGroup (Hf n)]
  [∀ n, Module K (Hf n)] (P : GysinPairing K d B H Bf Hf)

/-- The powers of `t` pass through a product from the second factor. -/
theorem mul_tPow {i j m n n' : ℕ} (h : j + m = n) (h' : j + i = n') (hi : i ≤ m) (b : B j)
    (z : H i) : P.mul h b (tPow P.tH i m z) = tPow P.tH n' n (P.mul h' b z) := by
  have hd := P.gysinH.pos
  by_cases hk : ∃ k, d * k + i = m
  · obtain ⟨k, hk⟩ := hk
    induction k generalizing m n with
    | zero =>
      obtain rfl : i = m := by omega
      obtain rfl : n' = n := by omega
      rw [tPow_self _ hd, tPow_self _ hd]
    | succ k ih =>
      rw [Nat.mul_succ] at hk
      have h₁ : d + (d * k + i) = m := by omega
      rw [← t_tPow P.tH hd h₁ (by omega), P.mul_t h₁ h rfl (by omega), ih rfl (by omega) rfl,
        t_tPow P.tH hd _ (by omega)]
  · rw [tPow_eq_zero _ hk, tPow_eq_zero _ fun ⟨k, hk'⟩ => hk ⟨k, by omega⟩, LinearMap.zero_apply,
      LinearMap.zero_apply, map_zero]

/-- The powers of `t` pass through a product from the first factor. -/
theorem tPow_mul {i j m n n' : ℕ} (h : m + j = n) (h' : i + j = n') (hi : i ≤ m) (b : B i)
    (z : H j) : P.mul h (tPow P.tB i m b) z = tPow P.tH n' n (P.mul h' b z) := by
  have hd := P.gysinH.pos
  by_cases hk : ∃ k, d * k + i = m
  · obtain ⟨k, hk⟩ := hk
    induction k generalizing m n with
    | zero =>
      obtain rfl : i = m := by omega
      obtain rfl : n' = n := by omega
      rw [tPow_self _ hd, tPow_self _ hd]
    | succ k ih =>
      rw [Nat.mul_succ] at hk
      have h₁ : d + (d * k + i) = m := by omega
      rw [← t_tPow P.tB hd h₁ (by omega), P.t_mul h₁ h rfl (by omega), ih rfl (by omega) rfl,
        t_tPow P.tH hd _ (by omega)]
  · rw [tPow_eq_zero _ hk, tPow_eq_zero _ fun ⟨k, hk'⟩ => hk ⟨k, by omega⟩, LinearMap.zero_apply,
      map_zero, LinearMap.zero_apply, LinearMap.zero_apply]

/-- **Duality of formal dimension** `n`: the spaces `H̄ⁱ`, `B̄ⁱ` vanish for `i > n`, `dim H̄ⁿ = 1`,
and the products `B̄ⁱ × H̄ⁿ⁻ⁱ → H̄ⁿ` are nondegenerate. -/
structure IsDuality (n : ℕ) : Prop where
  subsingletonB : ∀ i > n, Subsingleton (Bf i)
  subsingletonH : ∀ i > n, Subsingleton (Hf i)
  finrank_top : Module.finrank K (Hf n) = 1
  exists_left : ∀ {j} {x : Hf j}, x ≠ 0 → ∃ (i : ℕ) (h : i + j = n) (a : Bf i), P.mulF h a x ≠ 0
  exists_right : ∀ {i} {a : Bf i}, a ≠ 0 → ∃ (j : ℕ) (h : i + j = n) (x : Hf j), P.mulF h a x ≠ 0

section Duality

variable {P} {n : ℕ} (hP : P.IsDuality n) (hT : ∀ i, Surjective (P.πB i))

include hP hT

/-- **Lemma VII.6.3, algebraic part** (Bredon, *Introduction to Compact Transformation Groups*,
p. 402): if `π y ≠ 0` for `y ∈ Hᵉ`, then there is `b ∈ Bⁿ⁻ᵉ` with `π(b y) ≠ 0`. -/
theorem exists_mul_ne_zero {e : ℕ} {y : H e} (hy : P.πH e y ≠ 0) :
    ∃ (j : ℕ) (h : j + e = n) (b : B j), P.πH n (P.mul h b y) ≠ 0 := by
  obtain ⟨j, h, a, ha⟩ := hP.exists_left hy
  obtain ⟨b, rfl⟩ := hT j a
  exact ⟨j, h, b, by rwa [P.π_mul]⟩

/-- **Lemma VII.6.2** (Bredon, *Introduction to Compact Transformation Groups*, p. 401), algebraic
form for Gysin sequences of degree `d ≥ 2`: under duality the map `π : H → H̄` is onto if
`π : B → B̄` is. A class of least degree that is killed by a power of `t` would have a product in
`Hⁿ` with the same property, but `t` is injective on `Hⁱ` for `i ≥ n`. -/
theorem surjective_of_isDuality (hd : 2 ≤ d) (i : ℕ) : Surjective (P.πH i) := by
  have S := P.gysinH
  -- the map `t` is injective in the degrees `≥ n`
  have h₁ {e m : ℕ} (he : n ≤ e) (h : d + e = m) : Injective (P.tH e m h) := by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have := hP.subsingletonH m (by omega)
    exact (S.surjective_iff_injective h).1 fun y => ⟨0, Subsingleton.elim _ _⟩
  have h₂ {k e m : ℕ} (he : n ≤ e) (h : d * k + e = m) : Injective (tPow P.tH e m) := by
    induction k generalizing m with
    | zero =>
      obtain rfl : e = m := by omega
      exact fun x y hxy => by rwa [tPow_self _ S.pos, tPow_self _ S.pos] at hxy
    | succ k ih =>
      have h' : d + (d * k + e) = m := by rw [← h, Nat.mul_succ]; omega
      intro x y hxy
      rw [← t_tPow P.tH S.pos h' (by omega), ← t_tPow P.tH S.pos h' (by omega)] at hxy
      exact ih rfl (h₁ (by omega) h' hxy)
  -- classes that are killed by a power of `t` are zero
  have h₃ : ∀ (e k : ℕ) (z : H e), tPow P.tH e (d * k + e) z = 0 → z = 0 := by
    intro e
    induction e using Nat.strong_induction_on with
    | _ e ih =>
      intro k z hz
      have hπ : P.πH e z = 0 := by
        by_contra hne
        obtain ⟨j, h, b, hb⟩ := exists_mul_ne_zero hP hT hne
        refine hb ?_
        have h0 : P.mul h b z = 0 := (injective_iff_map_eq_zero _).1 (h₂ (k := k) le_rfl rfl) _
          ((P.mul_tPow (m := d * k + e) (n := d * k + n) (by omega) h (by omega) b z).symm.trans
            (by rw [hz, map_zero]))
        rw [h0, map_zero]
      rcases Nat.lt_or_ge e d with he | he
      · exact (injective_iff_map_eq_zero _).1 (S.injective_π e he) _ hπ
      · have h := Nat.add_sub_cancel' he
        have := S.pos
        obtain ⟨z', rfl⟩ := (S.exact_t_π h z).1 hπ
        have hz' : z' = 0 := ih _ (by omega) (k + 1) z' (by
          have e₁ := tPow_t P.tH S.pos h (k := k) rfl z'
          rw [hz] at e₁
          rw [show d * (k + 1) + (e - d) = d * k + e by rw [Nat.mul_succ]; omega]
          exact e₁.symm)
        rw [hz', map_zero]
  refine S.forall_surjective_iff.2 (fun e m h => (injective_iff_map_eq_zero _).2 fun z hz => ?_) i
  refine h₃ e 1 z ?_
  have h' : d + e = d * 1 + e := by omega
  rw [tPow_one P.tH S.pos h']
  subst h
  have key : ∀ {m} (h' : d + e = m), P.tH e m h' z = 0 := by
    rintro _ rfl
    exact hz
  exact key h'

end Duality

section Coordinates

variable {P} {s : ∀ n, Hf n →ₗ[K] H n} (hs : ∀ n x, P.πH n (s n x) = x)

omit P in
/-- **A class that is not zero has a last coordinate that is not zero.** -/
theorem exists_last_coord {t : ∀ i n, d + i = n → H i →ₗ[K] H n} {π : ∀ n, H n →ₗ[K] Hf n}
    {δ : ∀ n i, d + i = n + 1 → Hf n →ₗ[K] H i} (S : IsGysinSequence d t π δ)
    (hs : ∀ n x, π n (s n x) = x) {m : ℕ} {z : H m} (hz : z ≠ 0) :
    ∃ i, (∃ k, d * k + i = m) ∧ S.coord hs i m z ≠ 0 ∧ ∀ j, i < j → S.coord hs j m z = 0 := by
  classical
  have h₁ : ∃ i, S.coord hs i m z ≠ 0 := by
    by_contra! h
    exact hz (S.eq_of_coord hs fun i => (h i).trans (map_zero _).symm)
  have h₂ : ∀ i, S.coord hs i m z ≠ 0 → ∃ k, d * k + i = m := fun i hi => by
    by_contra h
    exact hi (S.coord_eq_zero hs h z)
  have h₂' : ∀ i, S.coord hs i m z ≠ 0 → i ≤ m := fun i hi => by
    obtain ⟨k, hk⟩ := h₂ i hi
    omega
  obtain ⟨i₀, hi₀⟩ := h₁
  have h₃ := Nat.findGreatest_spec (P := fun i => S.coord hs i m z ≠ 0) (h₂' i₀ hi₀) hi₀
  refine ⟨_, h₂ _ h₃, h₃, fun j hj => ?_⟩
  by_contra h
  exact absurd hj (not_lt.2 (Nat.le_findGreatest (h₂' j h) h))

variable {n : ℕ} (hP : P.IsDuality n) (hT : ∀ i, Surjective (P.πB i))

include hP hT in
/-- **Nondegeneracy for** `H`: for `z ≠ 0` there is `b` such that the coordinate of `b z` in the
formal dimension `n` is not zero. -/
theorem exists_coord_mul_ne_zero {m : ℕ} {z : H m} (hz : z ≠ 0) :
    ∃ (j : ℕ) (b : B j), P.gysinH.coord hs n (j + m) (P.mul rfl b z) ≠ 0 := by
  have S := P.gysinH
  obtain ⟨i, ⟨k, hk⟩, hi, hj⟩ := exists_last_coord P.gysinH hs hz
  obtain ⟨j, h, a, ha⟩ := hP.exists_left hi
  obtain ⟨b, rfl⟩ := hT j a
  refine ⟨j, b, ?_⟩
  rw [← S.sum_coord hs m z, map_sum, map_sum, sum_eq_single i]
  · rw [P.mul_tPow rfl h (by omega), S.coord_tPow hs le_rfl (k := k) (by omega), S.coord_self hs,
      P.π_mul, hs]
    exact ha
  · intro i' hi' hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [P.mul_tPow rfl rfl (Nat.lt_succ_iff.1 (mem_range.1 hi')),
        S.coord_tPow_of_lt hs (by omega)]
    · rw [hj i' hlt, map_zero, map_zero, map_zero, map_zero]
  · exact fun h => absurd (mem_range.2 (by omega)) h

include hs hP hT in
/-- **Nondegeneracy for** `B`: an element `z ≠ 0` of `B` has a product with an element of `H` that
is not zero. -/
theorem exists_mul_right_ne_zero {m : ℕ} {z : B m} (hz : z ≠ 0) :
    ∃ (j : ℕ) (y : H j), P.mul (rfl : m + j = m + j) z y ≠ 0 := by
  have S := P.gysinH
  obtain ⟨s', hs'⟩ := IsGysinSequence.exists_section hT
  obtain ⟨i, ⟨k, hk⟩, hi, hj⟩ := exists_last_coord P.gysinB hs' hz
  obtain ⟨j, h, x, hx⟩ := hP.exists_right hi
  refine ⟨j, s j x, fun h0 => ?_⟩
  have e := congrArg (S.coord hs n (m + j)) h0
  rw [map_zero, ← P.gysinB.sum_coord hs' m z, map_sum, LinearMap.sum_apply, map_sum,
    sum_eq_single i] at e
  · rw [P.tPow_mul rfl h (by omega), S.coord_tPow hs le_rfl (k := k) (by omega), S.coord_self hs,
      P.π_mul, hs, hs'] at e
    exact hx e
  · intro i' hi' hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [P.tPow_mul rfl rfl (Nat.lt_succ_iff.1 (mem_range.1 hi')),
        S.coord_tPow_of_lt hs (by omega)]
    · rw [hj i' hlt, map_zero, map_zero, map_zero, LinearMap.zero_apply, map_zero]
  · exact fun h => absurd (mem_range.2 (by omega)) h

end Coordinates

omit P in
/-- **Finite dimension**: if the spaces `Fⁱ` of a Gysin sequence are finite dimensional and `π` has
a section, then the spaces `Hᵐ` are finite dimensional. -/
theorem finiteDimensional_of_section {t : ∀ i n, d + i = n → H i →ₗ[K] H n}
    {π : ∀ n, H n →ₗ[K] Hf n} {δ : ∀ n i, d + i = n + 1 → Hf n →ₗ[K] H i}
    (S : IsGysinSequence d t π δ) (hπ : ∀ n, Surjective (π n))
    (hF : ∀ i, FiniteDimensional K (Hf i)) (m : ℕ) : FiniteDimensional K (H m) := by
  obtain ⟨s, hs⟩ := IsGysinSequence.exists_section hπ
  exact Module.Finite.equiv (S.coordEquiv hs m)

/-! ### Maps to a Gysin pairing with multiplicative sections -/

section Fixed

variable {B' H' Bf' Hf' : ℕ → Type*} [∀ n, AddCommGroup (B' n)] [∀ n, Module K (B' n)]
  [∀ n, AddCommGroup (H' n)] [∀ n, Module K (H' n)] [∀ n, AddCommGroup (Bf' n)]
  [∀ n, Module K (Bf' n)] [∀ n, AddCommGroup (Hf' n)] [∀ n, Module K (Hf' n)]

/-- **Multiplicative sections** `ι` of the maps `π`. For a space with trivial action they are given
by the projection `EG ×_G Y → Y`. -/
structure Section (Q : GysinPairing K d B' H' Bf' Hf') where
  /-- The section of `B' → B̄'`. -/
  ιB : ∀ n, Bf' n →ₗ[K] B' n
  /-- The section of `H' → H̄'`. -/
  ιH : ∀ n, Hf' n →ₗ[K] H' n
  πB_ιB : ∀ n x, Q.πB n (ιB n x) = x
  πH_ιH : ∀ n x, Q.πH n (ιH n x) = x
  ι_mul : ∀ {i j n} (h : i + j = n) u x, ιH n (Q.mulF h u x) = Q.mul h (ιB i u) (ιH j x)

/-- **Maps of Gysin pairings**: maps of the modules that commute with the products, with `t` on `H`
and with `π` on `H`. -/
structure Hom (P : GysinPairing K d B H Bf Hf) (Q : GysinPairing K d B' H' Bf' Hf') where
  /-- The map `B → B'`. -/
  mapB : ∀ n, B n →ₗ[K] B' n
  /-- The map `H → H'`. -/
  mapH : ∀ n, H n →ₗ[K] H' n
  /-- The map `H̄ → H̄'`. -/
  mapHf : ∀ n, Hf n →ₗ[K] Hf' n
  map_mul : ∀ {i j n} (h : i + j = n) b z, mapH n (P.mul h b z) = Q.mul h (mapB i b) (mapH j z)
  map_t : ∀ i n h z, mapH n (P.tH i n h z) = Q.tH i n h (mapH i z)
  π_map : ∀ n z, Q.πH n (mapH n z) = mapHf n (P.πH n z)

omit P in
/-- **Finite dimension and maps**: let the spaces `H̄ⁱ` of a Gysin sequence be finite dimensional
and `π` onto. If there are surjective maps `Hᵐ → H'ᵐ`, `m > n`, to a second Gysin sequence with onto
maps `π'`, then the spaces `H̄'ⁱ` are finite dimensional. -/
theorem finiteDimensional_of_surjective {t : ∀ i n, d + i = n → H i →ₗ[K] H n}
    {π : ∀ n, H n →ₗ[K] Hf n} {δ : ∀ n i, d + i = n + 1 → Hf n →ₗ[K] H i}
    (S : IsGysinSequence d t π δ) (hπ : ∀ n, Surjective (π n))
    (hF : ∀ i, FiniteDimensional K (Hf i)) {t' : ∀ i n, d + i = n → H' i →ₗ[K] H' n}
    {π' : ∀ n, H' n →ₗ[K] Hf' n} {δ' : ∀ n i, d + i = n + 1 → Hf' n →ₗ[K] H' i}
    (S' : IsGysinSequence d t' π' δ') (hπ' : ∀ n, Surjective (π' n)) {n : ℕ}
    (g : ∀ m > n, ∃ g : H m →ₗ[K] H' m, Surjective g) (i : ℕ) : FiniteDimensional K (Hf' i) := by
  obtain ⟨s, hs⟩ := IsGysinSequence.exists_section hπ'
  have := finiteDimensional_of_section S hπ hF (d * (n + 1) + i)
  obtain ⟨g, hg⟩ := g (d * (n + 1) + i) (by
    have := Nat.le_mul_of_pos_left (n + 1) S.pos
    omega)
  have := Module.Finite.of_surjective g hg
  exact Module.Finite.of_injective (tPow t' i (d * (n + 1) + i) ∘ₗ s i) fun x y h =>
    (S'.coord_tPow_s hs (i := i) rfl x).2.symm.trans
      ((congrArg _ h).trans (S'.coord_tPow_s hs (i := i) rfl y).2)

variable {P} {Q : GysinPairing K d B' H' Bf' Hf'}

theorem Hom.map_tPow (f : P.Hom Q) (i m : ℕ) (z : H i) :
    f.mapH m (tPow P.tH i m z) = tPow Q.tH i m (f.mapH i z) :=
  GysinModules.map_tPow _ P.gysinH.pos (fun n => f.mapH n) (fun _ => map_zero _) f.map_t i m z

/-- **Socle classes**: classes `b ∈ H̄'` on which `B̄'⁰` acts by the function `χ` and that are
killed by the elements of positive degree. In the application `χ` is the evaluation on a component
of the fixed point set. -/
def IsSocleClass (Q : GysinPairing K d B' H' Bf' Hf') (χ : Bf' 0 → K) {q : ℕ} (b : Hf' q) : Prop :=
  (∀ u, Q.mulF (zero_add q) u b = χ u • b) ∧
    ∀ i > 0, ∀ (m : ℕ) (h : i + q = m) (u : Bf' i), Q.mulF h u b = 0

variable (σ : Q.Section) {χ : Bf' 0 → K}

/-- **The products of socle classes**: an element `h ∈ B'ʲ` acts on `tᵏ ι(b)`, for all socle classes
`b`, as a multiple `κ tˡ`, where `κ` depends only on `h`. -/
theorem exists_eigenvalue {j : ℕ} (h : B' j) : ∃ κ : K, ∀ {m q : ℕ} (_ : q ≤ m) (b : Hf' q),
    Q.IsSocleClass χ b → Q.mul rfl h (tPow Q.tH q m (σ.ιH q b)) =
      κ • tPow Q.tH m (j + m) (tPow Q.tH q m (σ.ιH q b)) := by
  refine ⟨χ (Q.gysinB.coord σ.πB_ιB 0 j h), fun {m q} hq b hb => ?_⟩
  conv_lhs => rw [← Q.gysinB.sum_coord σ.πB_ιB j h]
  rw [map_sum, LinearMap.sum_apply, sum_eq_single 0]
  · rw [Q.tPow_mul _ (zero_add m) j.zero_le, Q.mul_tPow _ (zero_add q) hq, ← σ.ι_mul, hb.1,
      map_smul, map_smul, map_smul]
  · intro i hi hi0
    rw [Q.tPow_mul _ rfl (Nat.lt_succ_iff.1 (mem_range.1 hi)), Q.mul_tPow _ rfl hq, ← σ.ι_mul,
      hb.2 i (Nat.pos_of_ne_zero hi0), map_zero, map_zero, map_zero]
  · exact fun h => absurd (mem_range.2 (Nat.succ_pos j)) h

/-- The classes `tᵏ ι(b)` determine `b`. -/
theorem injective_tPow_ι {q k m : ℕ} (h : d * k + q = m) :
    Injective fun b : Hf' q => tPow Q.tH q m (σ.ιH q b) := fun b b' e => by
  exact (Q.gysinH.coord_tPow_s σ.πH_ιH (i := q) h b).2.symm.trans
    ((congrArg _ e).trans (Q.gysinH.coord_tPow_s σ.πH_ιH (i := q) h b').2)

variable (f : P.Hom Q) {n : ℕ} (hP : P.IsDuality n) (hT : ∀ i, Surjective (P.πB i))
  (hJ : ∀ m > n, Bijective (f.mapH m)) {s : ∀ n, Hf n →ₗ[K] H n} (hs : ∀ n x, P.πH n (s n x) = x)

include hP hT hJ

/-- **Classes with a coordinate that vanishes**: let `z ∈ Hᵐ`, `m > n`, such that every element of
`B'` acts on `f(z)` as a multiple of a power of `t`. If the coordinate of `z` in the formal
dimension `n` is zero, then `z = 0`. -/
theorem eq_zero_of_coord_eq_zero {m : ℕ} (hm : n < m) {z : H m}
    (hz : ∀ {j : ℕ} (h : B' j), ∃ κ : K,
      Q.mul rfl h (f.mapH m z) = κ • tPow Q.tH m (j + m) (f.mapH m z))
    (h0 : P.gysinH.coord hs n m z = 0) : z = 0 := by
  by_contra hne
  obtain ⟨j, b, hb⟩ := exists_coord_mul_ne_zero hs hP hT hne
  obtain ⟨κ, hκ⟩ := hz (f.mapB j b)
  rw [← f.map_mul, ← f.map_tPow, ← map_smul] at hκ
  refine hb ?_
  rw [(hJ _ (by omega)).1 hκ, map_smul]
  by_cases hk : ∃ k, d * k + m = j + m
  · obtain ⟨k, hk⟩ := hk
    rw [P.gysinH.coord_tPow hs hm.le hk, h0, smul_zero]
  · rw [tPow_eq_zero _ hk, LinearMap.zero_apply, map_zero, smul_zero]

include σ

/-- A lift of `tᵏ ι(o)`, for a socle class `o ≠ 0`, has a coordinate in degree `n` that is not
zero. -/
theorem coord_ne_zero_of_socleClass {k r m : ℕ} (hk : d * k + r = m) (hm : n < m) {o : Hf' r}
    (ho : Q.IsSocleClass χ o) (ho0 : o ≠ 0) {z : H m}
    (hz : f.mapH m z = tPow Q.tH r m (σ.ιH r o)) : P.gysinH.coord hs n m z ≠ 0 := fun h => by
  have h₁ := eq_zero_of_coord_eq_zero f hP hT hJ hs hm (fun h => by
    obtain ⟨κ, hκ⟩ := exists_eigenvalue σ (χ := χ) h
    exact ⟨κ, hz ▸ hκ (by omega) o ho⟩) h
  rw [h₁, map_zero] at hz
  refine ho0 (injective_tPow_ι σ hk ?_)
  simp only [map_zero]
  exact hz.symm

variable (hd : 2 ≤ d)

include hd

/-- **The degree of a socle class** `o ≠ 0` is congruent to the formal dimension modulo `d`. -/
theorem exists_eq_add_mul {r : ℕ} (hr : r ≤ n) {o : Hf' r} (ho : Q.IsSocleClass χ o)
    (ho0 : o ≠ 0) : ∃ k, r + d * k = n := by
  obtain ⟨s, hs⟩ := IsGysinSequence.exists_section (surjective_of_isDuality hP hT hd)
  have hn : n + 1 ≤ d * (n + 1) := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨z, hz⟩ := (hJ (d * (n + 1) + r) (by omega)).2 (tPow Q.tH r _ (σ.ιH r o))
  have h := coord_ne_zero_of_socleClass σ f hP hT hJ hs rfl (by omega) ho ho0 hz
  by_contra hne
  refine h (P.gysinH.coord_eq_zero hs (fun ⟨k, hk⟩ => hne ⟨n + 1 - k, ?_⟩) z)
  have hk' : k ≤ n + 1 := by
    by_contra hlt
    have := Nat.mul_le_mul_left d (not_le.1 hlt).le
    have := Nat.mul_le_mul_left d (Nat.succ_le_of_lt (not_le.1 hlt))
    rw [Nat.mul_succ] at this
    omega
  have := Nat.mul_le_mul_left d hk'
  rw [Nat.mul_sub]
  omega

/-- **Two socle classes are proportional** in `H'`, after multiplication with powers of `t`. -/
theorem exists_smul_of_socleClass {q r : ℕ} (hq : q ≤ n) (hr : r ≤ n) {b : Hf' q} {o : Hf' r}
    (hb : Q.IsSocleClass χ b) (ho : Q.IsSocleClass χ o) (ho0 : o ≠ 0) : ∃ γ : K,
      tPow Q.tH q (d + n) (σ.ιH q b) = γ • tPow Q.tH r (d + n) (σ.ιH r o) := by
  obtain ⟨s, hs⟩ := IsGysinSequence.exists_section (surjective_of_isDuality hP hT hd)
  obtain ⟨k, hk⟩ := exists_eq_add_mul σ f hP hT hJ hd hr ho ho0
  have hm : n < d + n := by omega
  obtain ⟨z, hz⟩ := (hJ (d + n) hm).2 (tPow Q.tH q (d + n) (σ.ιH q b))
  obtain ⟨z', hz'⟩ := (hJ (d + n) hm).2 (tPow Q.tH r (d + n) (σ.ιH r o))
  have hne := coord_ne_zero_of_socleClass σ f hP hT hJ hs (k := k + 1)
    (by rw [Nat.mul_succ]; omega) hm ho ho0 hz'
  obtain ⟨γ, hγ⟩ := (finrank_eq_one_iff_of_ne_zero' _ hne).1 hP.finrank_top
    (P.gysinH.coord hs n (d + n) z)
  refine ⟨γ, sub_eq_zero.1 ?_⟩
  have h₀ : z - γ • z' = 0 := eq_zero_of_coord_eq_zero f hP hT hJ hs hm (fun h => by
    obtain ⟨κ, hκ⟩ := exists_eigenvalue σ (χ := χ) h
    refine ⟨κ, ?_⟩
    have h₁ := hκ (by omega : q ≤ d + n) b hb
    have h₂ := hκ (by omega : r ≤ d + n) o ho
    rw [← hz] at h₁
    rw [← hz'] at h₂
    rw [map_sub, map_smul, map_sub, map_smul, h₁, h₂, map_sub, map_smul, smul_sub,
      smul_comm γ κ]) (by rw [map_sub, map_smul, hγ, sub_self])
  rw [← hz, ← hz', ← map_smul, ← map_sub, h₀, map_zero]

/-- **Socle classes that are not zero have the same degree.** -/
theorem socleClass_eq_zero_of_ne {q r : ℕ} (hq : q ≤ n) (hr : r ≤ n) (hqr : q ≠ r) {b : Hf' q}
    {o : Hf' r} (hb : Q.IsSocleClass χ b) (ho : Q.IsSocleClass χ o) (ho0 : o ≠ 0) : b = 0 := by
  by_contra hb0
  obtain ⟨γ, hγ⟩ := exists_smul_of_socleClass σ f hP hT hJ hd hq hr hb ho ho0
  obtain ⟨k, hk⟩ := exists_eq_add_mul σ f hP hT hJ hd hq hb hb0
  obtain ⟨l, hl⟩ := exists_eq_add_mul σ f hP hT hJ hd hr ho ho0
  have h₁ := (Q.gysinH.coord_tPow_s σ.πH_ιH (i := q) (k := k + 1) (m := d + n)
    (by rw [Nat.mul_succ]; omega) b).2
  rw [hγ, map_smul, (Q.gysinH.coord_tPow_s σ.πH_ιH (k := l + 1)
    (by rw [Nat.mul_succ]; omega) o).1 hqr, smul_zero] at h₁
  exact hb0 h₁.symm

/-- **Socle classes of the same degree are proportional.** -/
theorem socleClass_eq_smul {r : ℕ} (hr : r ≤ n) {b o : Hf' r} (hb : Q.IsSocleClass χ b)
    (ho : Q.IsSocleClass χ o) (ho0 : o ≠ 0) : ∃ γ : K, b = γ • o := by
  by_cases hb0 : b = 0
  · exact ⟨0, by rw [hb0, zero_smul]⟩
  obtain ⟨γ, hγ⟩ := exists_smul_of_socleClass σ f hP hT hJ hd hr hr hb ho ho0
  obtain ⟨k, hk⟩ := exists_eq_add_mul σ f hP hT hJ hd hr hb hb0
  refine ⟨γ, injective_tPow_ι σ (k := k + 1) (m := d + n) (by rw [Nat.mul_succ]; omega) ?_⟩
  simp only [map_smul]
  exact hγ

/-- **Nondegeneracy in** `Q`: a class of `B̄'` that is not zero has a product with a class of `H̄'`
that is not zero. -/
theorem exists_mulF_ne_zero (hJ' : ∀ m > n, Bijective (f.mapB m)) {q : ℕ} {u : Bf' q}
    (hu : u ≠ 0) : ∃ (i : ℕ) (v : Hf' i), Q.mulF (rfl : q + i = q + i) u v ≠ 0 := by
  obtain ⟨s, hs⟩ := IsGysinSequence.exists_section (surjective_of_isDuality hP hT hd)
  have hn : n + 1 ≤ d * (n + 1) := Nat.le_mul_of_pos_left _ (by omega)
  let m := d * (n + 1) + q
  obtain ⟨z, hz⟩ := (hJ' m (by omega)).2 (tPow Q.tB q m (σ.ιB q u))
  have hz0 : z ≠ 0 := fun h => by
    rw [h, map_zero] at hz
    exact hu ((Q.gysinB.coord_tPow_s σ.πB_ιB (i := q) (m := m) rfl u).2.symm.trans
      (by rw [← hz, map_zero]))
  obtain ⟨j, y, hy⟩ := exists_mul_right_ne_zero hs hP hT hz0
  have hJy : f.mapH (m + j) (P.mul rfl z y) ≠ 0 := fun h =>
    hy ((hJ _ (by omega)).1 (h.trans (map_zero _).symm))
  rw [f.map_mul, hz] at hJy
  by_contra! h
  refine hJy ?_
  rw [← Q.gysinH.sum_coord σ.πH_ιH j (f.mapH j y), map_sum]
  refine sum_eq_zero fun i hi => ?_
  rw [Q.tPow_mul _ rfl (by omega), Q.mul_tPow _ rfl (Nat.lt_succ_iff.1 (mem_range.1 hi)),
    ← σ.ι_mul, h, map_zero, map_zero, map_zero]

/-- **The top degree**: the map `H̄ⁿ → H̄'ⁿ` is onto for the formal dimension `n`. -/
theorem surjective_top : Surjective (f.mapHf n) := fun v => by
  obtain ⟨s, hs⟩ := IsGysinSequence.exists_section (surjective_of_isDuality hP hT hd)
  obtain ⟨z, hz⟩ := (hJ (d + n) (by omega)).2 (tPow Q.tH n (d + n) (σ.ιH n v))
  have hk : d * 1 + n = d + n := by omega
  have h := congrArg (Q.gysinH.coord σ.πH_ιH n (d + n)) hz
  rw [(Q.gysinH.coord_tPow_s σ.πH_ιH (i := n) hk v).2] at h
  refine ⟨P.gysinH.coord hs n (d + n) z, Eq.trans ?_ h⟩
  conv_rhs => rw [← P.gysinH.sum_coord hs (d + n) z]
  rw [map_sum, map_sum, sum_eq_single n]
  · rw [f.map_tPow, Q.gysinH.coord_tPow _ le_rfl hk, Q.gysinH.coord_self, f.π_map, hs]
  · intro i _ hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [f.map_tPow, Q.gysinH.coord_tPow_of_lt _ hlt]
    · have := hP.subsingletonH i hlt
      rw [Subsingleton.elim (P.gysinH.coord hs i (d + n) z) 0, map_zero, map_zero, map_zero,
        map_zero]
  · exact fun h => absurd (mem_range.2 (by omega)) h

end Fixed

end GysinPairing

end TopComb.GysinModules
