module

public import TopComb.OrientedMatroid.InvolutionCircuits
public import TopComb.OrientedMatroid.UnderlyingMatroid

/-!
# Isomorphisms of oriented matroids

* `OrientedMatroid.IsSignedIso M N π ε`: the oriented matroids `M` on `I` and `N` on `J` correspond
  to each other under the relabeling `π : I ≃ J` and the reorientation of the elements `i` with
  `ε i = -1`. The definition uses the covectors; by `OrientedMatroid.isSignedIso_iff_circuits` the
  circuits can be used as well. The rank is the same (`OrientedMatroid.IsSignedIso.rank_eq`).
* `InvolutionOrientedMatroid.Iso`: a bijection that commutes with the involutions and preserves the
  circuits.
* `InvolutionOrientedMatroid.nonempty_iso_ofOrientedMatroid_iff`: for the oriented matroids
  `(I × ℤˣ, *, 𝒞)` that are given by sign vectors these are the signed isomorphisms.
* `InvolutionOrientedMatroid.nonempty_iso_signed`: every oriented matroid `(E, *, 𝒞)` is of this
  form, up to isomorphism.
-/

@[expose] public section

open Set

namespace TopComb

open SignVector

namespace OrientedMatroid

variable {I J : Type*} {M : OrientedMatroid I} {N : OrientedMatroid J} {π : I ≃ J} {ε : I → ℤˣ}

/-- The sign vector on `I` of a sign vector on `J` for a relabeling and a reorientation. -/
def twist (π : I ≃ J) (ε : I → ℤˣ) (X : J → SignType) : I → SignType :=
  fun i => SignType.sign (ε i : ℤ) * X (π i)

private theorem mul_sign_aux : ∀ (u : ℤˣ) (a : SignType),
    SignType.sign (u : ℤ) * (SignType.sign (u : ℤ) * a) = a := by decide

private theorem mul_sign_aux₂ : ∀ (u : ℤˣ) (a : SignType),
    SignType.sign (u : ℤ) * a = 0 ↔ a = 0 := by
  decide

private theorem mul_sign_aux₃ : ∀ (u : ℤˣ) (a b : SignType),
    (SignType.sign (u : ℤ) * a) * (SignType.sign (u : ℤ) * b) = a * b := by decide

theorem twist_surjective (π : I ≃ J) (ε : I → ℤˣ) : Function.Surjective (twist π ε) := fun X =>
  ⟨fun j => SignType.sign (ε (π.symm j) : ℤ) * X (π.symm j), funext fun i => by
    simp [twist, mul_sign_aux]⟩

@[simp]
theorem twist_eq_zero_iff {X : J → SignType} {i : I} : twist π ε X i = 0 ↔ X (π i) = 0 :=
  mul_sign_aux₂ _ _

theorem twist_injective (π : I ≃ J) (ε : I → ℤˣ) : Function.Injective (twist π ε) := by
  intro X Y h
  funext j
  obtain ⟨i, rfl⟩ := π.surjective j
  have h1 := congrArg (SignType.sign (ε i : ℤ) * ·) (congrFun h i)
  simpa only [twist, mul_sign_aux] using h1

@[simp]
theorem twist_zero : twist π ε (0 : J → SignType) = 0 := by
  funext i
  simp [twist]

theorem twist_conforms_iff {X Y : J → SignType} : twist π ε X ≤ₛ twist π ε Y ↔ X ≤ₛ Y := by
  constructor
  · intro h j hj
    obtain ⟨i, rfl⟩ := π.surjective j
    have h1 := h i fun h0 => hj (twist_eq_zero_iff.1 h0)
    have h2 := congrArg (SignType.sign (ε i : ℤ) * ·) h1
    simpa only [twist, mul_sign_aux] using h2
  · intro h i hi
    have h1 := h (π i) fun h0 => hi (twist_eq_zero_iff.2 h0)
    simp only [twist, h1]

theorem twist_orth_iff {X Y : J → SignType} : twist π ε X ⟂ₛ twist π ε Y ↔ X ⟂ₛ Y := by
  simp only [Orth, twist, mul_sign_aux₃]
  exact iff_congr (π.exists_congr_left.trans (by simp)) (π.exists_congr_left.trans (by simp))

/-- `M` and `N` correspond to each other under the relabeling `π` and the reorientation `ε`. -/
def IsSignedIso (M : OrientedMatroid I) (N : OrientedMatroid J) (π : I ≃ J) (ε : I → ℤˣ) : Prop :=
  ∀ X, twist π ε X ∈ M.covectors ↔ X ∈ N.covectors

variable [Finite I] [Finite J]

theorem IsSignedIso.mem_vectors_iff (h : IsSignedIso M N π ε) (X : J → SignType) :
    twist π ε X ∈ M.vectors ↔ X ∈ N.vectors := by
  rw [← covectors_dual, ← covectors_dual]
  change twist π ε X ∈ orthogonal M.covectors ↔ X ∈ orthogonal N.covectors
  rw [mem_orthogonal, mem_orthogonal]
  constructor
  · exact fun h1 Y hY => twist_orth_iff.1 (h1 _ ((h Y).2 hY))
  · intro h1 Y hY
    obtain ⟨Y, rfl⟩ := twist_surjective π ε Y
    exact twist_orth_iff.2 (h1 Y ((h Y).1 hY))

theorem IsSignedIso.mem_circuits_iff (h : IsSignedIso M N π ε) (X : J → SignType) :
    twist π ε X ∈ M.circuits ↔ X ∈ N.circuits := by
  refine and_congr (h.mem_vectors_iff X) (and_congr ?_ ?_)
  · rw [← twist_zero (π := π) (ε := ε), (twist_injective π ε).ne_iff]
  · constructor
    · intro h1 Y hY hY0 hYX
      refine twist_injective π ε (h1 _ ((h.mem_vectors_iff Y).2 hY) ?_ (twist_conforms_iff.2 hYX))
      rw [← twist_zero (π := π) (ε := ε)]
      exact (twist_injective π ε).ne hY0
    · intro h1 Y hY hY0 hYX
      obtain ⟨Y, rfl⟩ := twist_surjective π ε Y
      rw [h1 Y ((h.mem_vectors_iff Y).1 hY) (fun h0 => hY0 (h0 ▸ twist_zero))
        (twist_conforms_iff.1 hYX)]

/-- Signed isomorphisms in terms of circuits. -/
theorem isSignedIso_iff_circuits :
    IsSignedIso M N π ε ↔ ∀ X, twist π ε X ∈ M.circuits ↔ X ∈ N.circuits := by
  refine ⟨fun h => h.mem_circuits_iff, fun h X => ?_⟩
  rw [mem_covectors_iff_forall_circuits, mem_covectors_iff_forall_circuits]
  constructor
  · exact fun h1 C hC => twist_orth_iff.1 (h1 _ ((h C).2 hC))
  · intro h1 C hC
    obtain ⟨C, rfl⟩ := twist_surjective π ε C
    exact twist_orth_iff.2 (h1 C ((h C).1 hC))

/-- The rank is invariant under signed isomorphisms. -/
theorem IsSignedIso.rank_eq (h : IsSignedIso M N π ε) : M.rank = N.rank := by
  have h1 : M.toMatroid = N.toMatroid.comap π := by
    rw [← toMatroid_restrict]
    refine Matroid.ext_indep rfl fun A _ => ?_
    rw [indep_toMatroid, indep_toMatroid]
    refine forall₂_congr fun e _ => ?_
    constructor
    · rintro ⟨X, hX, h2, h3⟩
      obtain ⟨X, rfl⟩ := twist_surjective π ε X
      exact ⟨_, ⟨X, (h X).1 hX, rfl⟩, fun h0 => h2 (twist_eq_zero_iff.2 h0),
        fun f hf hfe => twist_eq_zero_iff.1 (h3 f hf hfe)⟩
    · rintro ⟨_, ⟨X, hX, rfl⟩, h2, h3⟩
      exact ⟨_, (h X).2 hX, fun h0 => h2 (twist_eq_zero_iff.1 h0),
        fun f hf hfe => twist_eq_zero_iff.2 (h3 f hf hfe)⟩
  rw [rank, rank, h1, ← Matroid.eRk_univ_eq, Matroid.eRk_comap, image_univ, π.surjective.range_eq,
    Matroid.eRk_univ_eq]

end OrientedMatroid

namespace InvolutionOrientedMatroid

open OrientedMatroid

/-- An isomorphism of oriented matroids `(E, *, 𝒞)`: a bijection that commutes with the involutions
and preserves the circuits. -/
structure Iso {E E' : Type*} (O : InvolutionOrientedMatroid E) (O' : InvolutionOrientedMatroid E')
    extends E ≃ E' where
  /-- The bijection commutes with the involutions. -/
  map_star : ∀ x, toFun (O.star x) = O'.star (toFun x)
  /-- The bijection preserves the circuits. -/
  image_mem_circuits_iff : ∀ C : Set E, toFun '' C ∈ O'.circuits ↔ C ∈ O.circuits

variable {I J : Type*} [Finite I] [Finite J] {M : OrientedMatroid I} {N : OrientedMatroid J}

theorem mem_circuits_ofOrientedMatroid {X : I → SignType} :
    graphSet X ∈ (ofOrientedMatroid M).circuits ↔ X ∈ M.circuits :=
  ⟨fun ⟨_, hY, h⟩ => graphSet_injective h ▸ hY, fun h => ⟨X, h, rfl⟩⟩

private theorem unit_aux : ∀ (u v : ℤˣ) (a : SignType),
    a = SignType.sign ((u * v : ℤˣ) : ℤ) ↔
      SignType.sign (u : ℤ) * a = SignType.sign (v : ℤ) := by decide

private theorem unit_aux₂ : ∀ u : ℤˣ, u = 1 ∨ u = -1 := by decide

private theorem unit_aux₃ : ∀ u v : ℤˣ, u * (u * v) = v := by decide

/-- The bijection of `I × ℤˣ` with `J × ℤˣ` for a relabeling and a reorientation. -/
def signedEquiv (π : I ≃ J) (ε : I → ℤˣ) : I × ℤˣ ≃ J × ℤˣ where
  toFun p := (π p.1, ε p.1 * p.2)
  invFun p := (π.symm p.1, ε (π.symm p.1) * p.2)
  left_inv p := by simp [unit_aux₃]
  right_inv p := by simp [unit_aux₃]

omit [Finite I] [Finite J] in
theorem image_signedEquiv_graphSet (π : I ≃ J) (ε : I → ℤˣ) (X : J → SignType) :
    signedEquiv π ε '' graphSet (twist π ε X) = graphSet X := by
  ext q
  obtain ⟨⟨i, u⟩, rfl⟩ := (signedEquiv π ε).surjective q
  rw [(signedEquiv π ε).injective.mem_set_image]
  exact (unit_aux _ _ _).symm

/-- A signed isomorphism is an isomorphism of the oriented matroids on `I × ℤˣ` and `J × ℤˣ`. -/
def isoOfIsSignedIso {π : I ≃ J} {ε : I → ℤˣ} (h : IsSignedIso M N π ε) :
    Iso (ofOrientedMatroid M) (ofOrientedMatroid N) where
  toEquiv := signedEquiv π ε
  map_star p := by
    change (π p.1, ε p.1 * -p.2) = (π p.1, -(ε p.1 * p.2))
    rw [mul_neg]
  image_mem_circuits_iff C := by
    constructor
    · rintro ⟨X, hX, h1⟩
      rw [← image_signedEquiv_graphSet π ε X] at h1
      have h2 : graphSet (twist π ε X) = C := (signedEquiv π ε).injective.image_injective h1
      rw [← h2, mem_circuits_ofOrientedMatroid]
      exact (h.mem_circuits_iff X).2 hX
    · rintro ⟨X, hX, rfl⟩
      obtain ⟨X, rfl⟩ := twist_surjective π ε X
      change signedEquiv π ε '' _ ∈ _
      rw [image_signedEquiv_graphSet, mem_circuits_ofOrientedMatroid]
      exact (h.mem_circuits_iff X).1 hX

/-- The isomorphisms of the oriented matroids on `I × ℤˣ` and `J × ℤˣ` are the signed
isomorphisms. -/
theorem nonempty_iso_ofOrientedMatroid_iff :
    Nonempty (Iso (ofOrientedMatroid M) (ofOrientedMatroid N)) ↔ ∃ π ε, IsSignedIso M N π ε := by
  refine ⟨fun ⟨φ⟩ => ?_, fun ⟨π, ε, h⟩ => ⟨isoOfIsSignedIso h⟩⟩
  have hneg : ∀ i u, φ.toEquiv (i, -u) = ((φ.toEquiv (i, u)).1, -(φ.toEquiv (i, u)).2) :=
    fun i u => φ.map_star (i, u)
  -- the relabeling and the reorientation
  have hφ : ∀ i u, φ.toEquiv (i, u) = ((φ.toEquiv (i, 1)).1, (φ.toEquiv (i, 1)).2 * u) := by
    intro i u
    rcases unit_aux₂ u with rfl | rfl
    · rw [mul_one]
    · rw [hneg i 1, mul_neg, mul_one]
  have hinj : Function.Injective fun i => (φ.toEquiv (i, 1)).1 := by
    intro i j (hij : (φ.toEquiv (i, 1)).1 = (φ.toEquiv (j, 1)).1)
    have h1 : φ.toEquiv (i, (φ.toEquiv (i, 1)).2 * (φ.toEquiv (j, 1)).2) = φ.toEquiv (j, 1) := by
      rw [hφ i, unit_aux₃]
      exact Prod.ext hij rfl
    exact congrArg Prod.fst (φ.toEquiv.injective h1)
  have hsurj : Function.Surjective fun i => (φ.toEquiv (i, 1)).1 := by
    intro j
    obtain ⟨⟨i, u⟩, hi⟩ := φ.toEquiv.surjective (j, 1)
    refine ⟨i, ?_⟩
    rw [hφ i u] at hi
    exact congrArg Prod.fst hi
  refine ⟨Equiv.ofBijective _ ⟨hinj, hsurj⟩, fun i => (φ.toEquiv (i, 1)).2, ?_⟩
  rw [isSignedIso_iff_circuits]
  intro X
  have h1 := φ.image_mem_circuits_iff (graphSet (twist (Equiv.ofBijective _ ⟨hinj, hsurj⟩)
    (fun i => (φ.toEquiv (i, 1)).2) X))
  have h2 : φ.toFun = signedEquiv (Equiv.ofBijective _ ⟨hinj, hsurj⟩)
      fun i => (φ.toEquiv (i, 1)).2 := funext fun p => hφ p.1 p.2
  rw [h2, image_signedEquiv_graphSet, mem_circuits_ofOrientedMatroid,
    mem_circuits_ofOrientedMatroid] at h1
  exact h1.symm

variable {E : Type*} [Finite E] (O : InvolutionOrientedMatroid E)

private theorem unit_aux₄ : ∀ a : SignType, a ≠ 0 →
    SignType.sign ((if a = 1 then 1 else -1 : ℤˣ) : ℤ) = a := by decide

private theorem unit_aux₅ : ∀ (a : SignType) (u : ℤˣ), a ≠ 0 →
    SignType.sign (u : ℤ) = a ∨ SignType.sign (u : ℤ) = -a := by decide

private theorem unit_aux₆ : ∀ u v : ℤˣ,
    SignType.sign (u : ℤ) = SignType.sign (v : ℤ) → u = v := by decide

/-- **Every oriented matroid** `(E, *, 𝒞)` is isomorphic to the oriented matroid `(I × ℤˣ, *, 𝒞)`
that is given by sign vectors on the set `I` of the pairs `{x, x*}`. -/
theorem nonempty_iso_signed : Nonempty (Iso O (ofOrientedMatroid O.toOrientedMatroid)) := by
  let u : E → ℤˣ := fun x => if O.sgn x = 1 then 1 else -1
  have hu : ∀ x, SignType.sign (u x : ℤ) = O.sgn x := fun x => unit_aux₄ _ (O.sgn_ne_zero x)
  have hbij : Function.Bijective fun x => (O.pair x, u x) := by
    constructor
    · intro x y hxy
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxy
      exact O.eq_of_pair_eq_of_sgn_eq h1 (by
        rw [← hu, ← hu]
        exact congrArg (fun v : ℤˣ => SignType.sign (v : ℤ)) h2)
    · rintro ⟨e, v⟩
      obtain ⟨x, rfl⟩ := O.pair_surjective e
      rcases unit_aux₅ _ v (O.sgn_ne_zero x) with h | h
      · exact ⟨x, Prod.ext rfl (unit_aux₆ _ _ ((hu x).trans h.symm))⟩
      · refine ⟨O.star x, Prod.ext (O.pair_star x) (unit_aux₆ _ _ ((hu _).trans ?_))⟩
        rw [O.sgn_star, h]
  refine ⟨⟨Equiv.ofBijective _ hbij, fun x => ?_, fun C => ?_⟩⟩
  · refine Prod.ext (O.pair_star x) (unit_aux₆ _ _ ((hu _).trans ?_))
    change _ = SignType.sign ((-u x : ℤˣ) : ℤ)
    have h1 := hu x
    rw [O.sgn_star, ← h1]
    generalize u x = v
    revert v
    decide
  · have key : ∀ X, (fun x => (O.pair x, u x)) '' O.toSet X = graphSet X := by
      intro X
      ext q
      obtain ⟨x, rfl⟩ := hbij.2 q
      rw [hbij.1.mem_set_image, O.mem_toSet, ← hu]
      rfl
    change (fun x => (O.pair x, u x)) '' C ∈ _ ↔ _
    constructor
    · rintro ⟨X, hX, h1⟩
      rw [← key X] at h1
      rw [← hbij.1.image_injective h1]
      exact O.mem_circuits_toOrientedMatroid.1 hX
    · intro hC
      obtain ⟨X, hX, rfl⟩ := O.exists_signedCircuit hC
      exact ⟨X, O.mem_circuits_toOrientedMatroid.2 hX, (key X).symm⟩

/-- The inverse of an isomorphism. -/
def Iso.symm {E E' : Type*} {O : InvolutionOrientedMatroid E} {O' : InvolutionOrientedMatroid E'}
    (φ : Iso O O') : Iso O' O where
  toEquiv := φ.toEquiv.symm
  map_star x := by
    have h := φ.map_star (φ.toEquiv.symm x)
    change φ.toEquiv _ = O'.star (φ.toEquiv _) at h
    rw [φ.toEquiv.apply_symm_apply] at h
    exact (φ.toEquiv.symm_apply_eq).2 h.symm
  image_mem_circuits_iff C := by
    have h := φ.image_mem_circuits_iff (φ.toEquiv.symm '' C)
    change φ.toEquiv '' _ ∈ _ ↔ _ at h
    rw [Equiv.image_symm_image] at h
    exact h.symm

/-- The composition of two isomorphisms. -/
def Iso.trans {E E' E'' : Type*} {O : InvolutionOrientedMatroid E}
    {O' : InvolutionOrientedMatroid E'} {O'' : InvolutionOrientedMatroid E''} (φ : Iso O O')
    (ψ : Iso O' O'') : Iso O O'' where
  toEquiv := φ.toEquiv.trans ψ.toEquiv
  map_star x := (congrArg ψ.toEquiv (φ.map_star x)).trans (ψ.map_star _)
  image_mem_circuits_iff C := by
    have h := ψ.image_mem_circuits_iff (φ.toFun '' C)
    rw [← image_comp] at h
    exact h.trans (φ.image_mem_circuits_iff C)

/-- **The rank** of the oriented matroid on `I × ℤˣ` of an oriented matroid on `I`. -/
theorem rank_ofOrientedMatroid (M : OrientedMatroid I) : (ofOrientedMatroid M).rank = M.rank := by
  obtain ⟨π, ε, h⟩ := nonempty_iso_ofOrientedMatroid_iff.1
    (ofOrientedMatroid M).nonempty_iso_signed
  exact h.rank_eq.symm

/-- The rank is invariant under isomorphisms. -/
theorem Iso.rank_eq {E' : Type*} [Finite E'] {O : InvolutionOrientedMatroid E}
    {O' : InvolutionOrientedMatroid E'} (φ : Iso O O') : O.rank = O'.rank := by
  obtain ⟨φ₁⟩ := O.nonempty_iso_signed
  obtain ⟨φ₂⟩ := O'.nonempty_iso_signed
  obtain ⟨π, ε, h⟩ := nonempty_iso_ofOrientedMatroid_iff.1 ⟨(φ₁.symm.trans φ).trans φ₂⟩
  exact h.rank_eq

end InvolutionOrientedMatroid

end TopComb
