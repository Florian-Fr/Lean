module

public import TopComb.KTheory.StructuredIndex.BundleComparison
public import TopComb.KTheory.StructuredIndex.EvenCoefficients
public import TopComb.KTheory.StructuredIndex.PoleDivisibility

/-!
# The representation spheres of the group of order two

* `TopComb.SignedSpace a n`: the space `ℂⁿ` with the action of the group of order two that is
  trivial on the first `a` coordinates and that changes the sign of the other coordinates.
* `TopComb.TwoGroup.exists_characters`: the characters of an element of the representation ring
  `R = ℤ ⊕ ℤσ` are `p + q` and `p - q` for integers `p` and `q`; if `p` and `q` are even, then the
  element is divisible by two (`TopComb.TwoGroup.two_dvd`).
* `TopComb.evenBott_signedSpace_two`: the coefficients of the symmetric families of type `1` over
  the sphere of `ℂ²` with the involution `y ↦ -y` are twice elements of the representation ring.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Module
open scoped Classical OnePoint

namespace TopComb

open EquivariantThom BurnsideRing EquivariantStable HopfSpace ExteriorCharacters

/-! ### Characters of the group of order two -/

namespace TwoGroup

/-- The sign character with complex values. -/
def signChar : TwoGroup →* ℂ :=
  (Int.castRingHom ℂ : ℤ →* ℂ).comp ((Units.coeHom ℤ).comp sign)

theorem signChar_gen : signChar gen = -1 := by simp [signChar, sign_gen]

/-- The class of the sign representation. -/
def signClass : repRing ℂ TwoGroup := SplitK0.of (FDRep.of (charRep signChar))

theorem atElement_signClass (g : TwoGroup) : atElement ℂ g signClass = signChar g := by
  rw [signClass, atElement_of]
  change LinearMap.trace ℂ ℂ (signChar g • LinearMap.id) = _
  rw [map_smul, LinearMap.trace_id, finrank_self, Nat.cast_one, smul_eq_mul, mul_one]

/-- Elements of the representation ring with the same characters are equal. -/
theorem ext_characters {r s : repRing ℂ TwoGroup} (h : atElement ℂ 1 r = atElement ℂ 1 s)
    (h' : atElement ℂ gen r = atElement ℂ gen s) : r = s :=
  repRingCharacter_injective (funext fun g ↦ by
    rcases g.eq_one_or with rfl | rfl
    · exact h
    · exact h')

/-- The characters of an element of the representation ring. -/
theorem exists_characters (r : repRing ℂ TwoGroup) :
    ∃ p q : ℤ, atElement ℂ 1 r = p + q ∧ atElement ℂ gen r = p - q := by
  induction r using SplitK0.induction_on with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | of V =>
    let γ : V.V →ₗ[ℂ] V.V := V.ρ gen
    have hγ : γ ∘ₗ γ = LinearMap.id := by
      change V.ρ gen * V.ρ gen = 1
      rw [← map_mul, gen_mul_gen, map_one]
    have h := trace_involution_comp (γ := γ) (p := LinearMap.id) (LinearMap.congr_fun hγ)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [LinearMap.comp_id] at h
    generalize finrank ℂ (LinearMap.range ((2 : ℂ)⁻¹ • (LinearMap.id + γ))) = a at h
    rw [LinearMap.range_id, finrank_top] at h
    refine ⟨a, finrank ℂ V.V - a, ?_, ?_⟩
    · rw [atElement_of, FDRep.char_one]
      push_cast
      ring
    · rw [atElement_of]
      refine h.trans ?_
      push_cast
      ring
  | add a b ha hb =>
    obtain ⟨p, q, h1, h2⟩ := ha
    obtain ⟨p', q', h1', h2'⟩ := hb
    refine ⟨p + p', q + q', ?_, ?_⟩
    · rw [map_add, h1, h1']
      push_cast
      ring
    · rw [map_add, h2, h2']
      push_cast
      ring
  | neg a ha =>
    obtain ⟨p, q, h1, h2⟩ := ha
    refine ⟨-p, -q, ?_, ?_⟩
    · rw [map_neg, h1]
      push_cast
      ring
    · rw [map_neg, h2]
      push_cast
      ring

/-- An element `p + qσ` with even numbers `p` and `q` is divisible by two. -/
theorem two_dvd {r : repRing ℂ TwoGroup} {p q : ℤ} (h : atElement ℂ 1 r = 2 * p + 2 * q)
    (h' : atElement ℂ gen r = 2 * p - 2 * q) : 2 ∣ r := by
  refine ⟨p + q * signClass, ext_characters ?_ ?_⟩
  · rw [h, map_mul, map_add, map_mul, atElement_signClass, map_one, map_ofNat, map_intCast,
      map_intCast]
    ring
  · rw [h', map_mul, map_add, map_mul, atElement_signClass, signChar_gen, map_ofNat, map_intCast,
      map_intCast]
    ring

end TwoGroup

/-! ### The spaces -/

/-- The space `ℂⁿ` with the action of the group of order two that changes the sign of the
coordinates with the numbers `i ≥ a`. -/
def SignedSpace (_a n : ℕ) : Type := EuclideanSpace ℂ (Fin n)

namespace SignedSpace

variable {a n : ℕ}

instance : NormedAddCommGroup (SignedSpace a n) :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℂ (Fin n)))

instance : InnerProductSpace ℂ (SignedSpace a n) :=
  inferInstanceAs (InnerProductSpace ℂ (EuclideanSpace ℂ (Fin n)))

instance : FiniteDimensional ℂ (SignedSpace a n) :=
  inferInstanceAs (FiniteDimensional ℂ (EuclideanSpace ℂ (Fin n)))

/-- The coordinates of a vector. -/
def coord (v : SignedSpace a n) (i : Fin n) : ℂ := WithLp.ofLp (p := 2) v i

/-- The vector with the given coordinates. -/
def ofCoord (f : Fin n → ℂ) : SignedSpace a n := WithLp.toLp 2 f

@[simp] theorem coord_ofCoord (f : Fin n → ℂ) (i : Fin n) :
    (ofCoord f : SignedSpace a n).coord i = f i := rfl

@[ext] theorem ext {v w : SignedSpace a n} (h : ∀ i, v.coord i = w.coord i) : v = w :=
  WithLp.ofLp_injective 2 (funext h)

@[simp] theorem coord_add (v w : SignedSpace a n) (i : Fin n) :
    (v + w).coord i = v.coord i + w.coord i := rfl

@[simp] theorem coord_smul (c : ℂ) (v : SignedSpace a n) (i : Fin n) :
    (c • v).coord i = c * v.coord i := rfl

@[simp] theorem coord_zero (i : Fin n) : (0 : SignedSpace a n).coord i = 0 := rfl

theorem norm_sq (v : SignedSpace a n) : ‖v‖ ^ 2 = ∑ i, ‖v.coord i‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq _

/-- The sign with which an element of the group acts on the coordinate with the number `i`. -/
def coordSign (a : ℕ) (g : TwoGroup) (i : ℕ) : ℤˣ := if i < a then 1 else g.sign

theorem coordSign_mul (g h : TwoGroup) (i : ℕ) :
    coordSign a (g * h) i = coordSign a g i * coordSign a h i := by
  unfold coordSign
  split_ifs
  · rfl
  · exact map_mul _ _ _

instance : DistribMulAction TwoGroup (SignedSpace a n) where
  smul g v := ofCoord fun i ↦ ((coordSign a g i : ℤ) : ℂ) * v.coord i
  one_smul v := by
    ext i
    change ((coordSign a 1 i : ℤ) : ℂ) * v.coord i = _
    simp [coordSign]
  mul_smul g h v := by
    ext i
    change ((coordSign a (g * h) i : ℤ) : ℂ) * v.coord i =
      ((coordSign a g i : ℤ) : ℂ) * (((coordSign a h i : ℤ) : ℂ) * v.coord i)
    rw [coordSign_mul, Units.val_mul, Int.cast_mul, mul_assoc]
  smul_zero g := ext fun i ↦ mul_zero _
  smul_add g v w := ext fun i ↦ mul_add _ _ _

theorem coord_twoGroup_smul (g : TwoGroup) (v : SignedSpace a n) (i : Fin n) :
    (g • v).coord i = ((coordSign a g i : ℤ) : ℂ) * v.coord i := rfl

instance : SMulCommClass TwoGroup ℂ (SignedSpace a n) where
  smul_comm _ _ _ := ext fun _ ↦ mul_left_comm _ _ _

instance : IsIsometricSMul TwoGroup (SignedSpace a n) where
  isometry_smul g := Isometry.of_dist_eq fun v w ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_sq, norm_sq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coord_twoGroup_smul, norm_mul]
    rcases Int.units_eq_one_or (coordSign a g i) with h | h <;> simp [h]

/-- For `n ≤ a` the action is trivial. -/
theorem smul_eq (h : n ≤ a) (g : TwoGroup) (v : SignedSpace a n) : g • v = v := by
  ext i
  rw [coord_twoGroup_smul, coordSign, ite_eq_left (i.2.trans_le h)]
  simp

/-- The isomorphism of `U ⊕ ℂⁿ` with `ℂⁿ⁺²`, where `U = ℂ²` has the action by signs. -/
def addTwo (a n : ℕ) : (SignSpace × SignedSpace a n) ≃ₗ[ℂ] SignedSpace a (n + 2) where
  toFun p := ofCoord (Fin.append p.2.coord ![p.1.fst, p.1.snd])
  invFun v := (.ofCoord (v.coord (Fin.natAdd n 0)) (v.coord (Fin.natAdd n 1)),
    ofCoord fun i ↦ v.coord (Fin.castAdd 2 i))
  map_add' p q := by
    ext i
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · simp
    · fin_cases i
      · simp
        rfl
      · simp
        rfl
  map_smul' c p := by
    ext i
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · simp
    · fin_cases i
      · simp
        rfl
      · simp
        rfl
  left_inv p := by
    refine Prod.ext (SignSpace.ext ?_ ?_) (ext fun i ↦ ?_) <;> simp
  right_inv v := by
    ext i
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · simp
    · fin_cases i <;> simp

theorem addTwo_smul (h : a ≤ n) (g : TwoGroup) (p : SignSpace × SignedSpace a n) :
    addTwo a n (g • p) = g • addTwo a n p := by
  have h1 (x : SignSpace) : (g • x).fst = ((g.sign : ℤ) : ℂ) * x.fst ∧
      (g • x).snd = ((g.sign : ℤ) : ℂ) * x.snd := by
    rw [SignSpace.twoGroup_smul]
    rcases Int.units_eq_one_or g.sign with h | h <;>
      simp [h, Units.neg_smul, SignSpace.fst_neg, SignSpace.snd_neg]
  have h2 (i : Fin 2) : coordSign a g (Fin.natAdd n i) = g.sign :=
    ite_eq_right (by rw [Fin.val_natAdd]; omega)
  ext i
  rw [coord_twoGroup_smul]
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
  · simp [addTwo, coord_twoGroup_smul]
  · rw [h2]
    fin_cases i
    · simpa [addTwo] using (h1 p.1).1
    · simpa [addTwo] using (h1 p.1).2

/-- The Euler class of `ℂⁿ` with the action by signs has the character `2ⁿ` at the involution. -/
theorem character_lambda_gen (n : ℕ) :
    atElement ℂ TwoGroup.gen (lambda (repObj TwoGroup (SignedSpace 0 n))) = 2 ^ n := by
  refine (character_lambda _ _).trans ?_
  have h : (1 : SignedSpace 0 n →ₗ[ℂ] SignedSpace 0 n) -
      DistribSMul.toLinearMap ℂ (SignedSpace 0 n) TwoGroup.gen =
        (2 : ℂ) • LinearMap.id := LinearMap.ext fun v ↦ by
    ext i
    change v.coord i - ((coordSign 0 TwoGroup.gen i : ℤ) : ℂ) * v.coord i = 2 * v.coord i
    simp [coordSign, TwoGroup.sign_gen]
    ring
  refine (congrArg LinearMap.det h).trans ?_
  have h1 : finrank ℂ (SignedSpace 0 n) = n := finrank_euclideanSpace_fin
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, h1]

theorem smul_origin (g : TwoGroup) :
    g • ((0 : SignedSpace a n) : OnePoint (SignedSpace a n)) = ((0 : SignedSpace a n) : _) :=
  congrArg (fun v : SignedSpace a n ↦ (v : OnePoint (SignedSpace a n))) (smul_zero g)

/-- For `n ≤ a` the action on the sphere is trivial. -/
theorem smul_onePoint_eq (h : n ≤ a) (g : TwoGroup) (y : OnePoint (SignedSpace a n)) :
    g • y = y := by
  induction y using OnePoint.rec with
  | infty => rfl
  | coe v =>
    exact congrArg (fun w : SignedSpace a n ↦ (w : OnePoint (SignedSpace a n))) (smul_eq h g v)

end SignedSpace

/-! ### Even coefficients -/

/-- The character of the class of a symmetric family at the neutral element is the rank. -/
theorem SymmetricFamily.fixedCharacter_one {X : Type*} [TopologicalSpace X] [MulAction TwoGroup X]
    {ε : ℂ} (A : SymmetricFamily X ε) (x : X) :
    fixedCharacter 1 x (one_smul _ x) (SplitK0.of A.bundle) = A.rank x := by
  refine (fixedCharacter_opBundle 1 x (one_smul _ x) A.rep A.idem A.continuous_idem A.idem_idem
    A.idem_smul).trans ?_
  rw [map_one]
  exact trace_eq_finrank_range (LinearMap.ext (A.idem_idem x))

/-- The coefficients of the symmetric families of type `-1` over `S⁰` are even. -/
theorem evenBott_signedSpace_zero (a : ℕ) : EvenBott (SignedSpace a 0) (-1) := fun A ↦ by
  let o : OnePoint (SignedSpace a 0) := ((0 : SignedSpace a 0) : OnePoint (SignedSpace a 0))
  have hi (g : TwoGroup) : g • (∞ : OnePoint (SignedSpace a 0)) = ∞ := rfl
  have hl (g : TwoGroup) : atElement ℂ g (lambda (repObj TwoGroup (SignedSpace a 0))) = 1 := by
    refine (character_lambda _ _).trans ?_
    have h : finrank ℂ (SignedSpace a 0) = 0 := finrank_euclideanSpace_fin
    have : Subsingleton (SignedSpace a 0) := finrank_zero_iff.1 h
    have : Subsingleton (repObj TwoGroup (SignedSpace a 0)).V := ‹Subsingleton (SignedSpace a 0)›
    exact LinearMap.det_eq_one_of_subsingleton _
  have h1 := fixedCharacter_origin_sub 1 (SignedSpace.smul_origin 1) (hi 1)
    (SplitK0.of A.bundle : ContinuousK TwoGroup (OnePoint (SignedSpace a 0)))
  have h2 := fixedCharacter_origin_sub TwoGroup.gen (SignedSpace.smul_origin _) (hi _)
    (SplitK0.of A.bundle : ContinuousK TwoGroup (OnePoint (SignedSpace a 0)))
  rw [hl, mul_one, A.fixedCharacter_one, A.fixedCharacter_one] at h1
  rw [hl, mul_one, A.fixedCharacter_bundle, A.fixedCharacter_bundle,
    A.fixedTrace_eq _ (SignedSpace.smul_origin _), A.fixedTrace_eq _ (hi _)] at h2
  obtain ⟨⟨p, hp⟩, ⟨r, hr⟩⟩ := A.even_ranks o
  obtain ⟨⟨p', hp'⟩, ⟨r', hr'⟩⟩ := A.even_ranks ∞
  rw [hr, hr'] at h1 h2
  rw [hp, hp'] at h2
  refine TwoGroup.two_dvd (p := p - p') (q := r - r' - (p - p')) (h1.symm.trans ?_)
    (h2.symm.trans ?_) <;> push_cast <;> ring

/-- **Periodicity** for the spaces `ℂⁿ`. -/
theorem EvenBott.signedSpace {a n : ℕ} (h : a ≤ n) {ε : ℂ} (hε : ε = 1 ∨ ε = -1)
    (h' : EvenBott (SignedSpace a n) (-ε)) : EvenBott (SignedSpace a (n + 2)) ε :=
  h'.periodicity (SignedSpace.addTwo a n) (SignedSpace.addTwo_smul h) hε

/-- The coefficients of the symmetric families of type `1` over the sphere of `ℂ²` with the
involution `y ↦ -y` are twice elements of the representation ring. -/
theorem evenBott_signedSpace_two : EvenBott (SignedSpace 0 2) 1 :=
  (evenBott_signedSpace_zero 0).signedSpace le_rfl (.inl rfl)

/-- The iterated periodicity. -/
theorem EvenBott.signedSpace_iterate {a n : ℕ} (h : a ≤ n) {ε : ℂ} (hε : ε = 1 ∨ ε = -1)
    (h' : EvenBott (SignedSpace a n) ε) (k : ℕ) :
    EvenBott (SignedSpace a (n + 2 * k)) ((-1) ^ k * ε) := by
  induction k with
  | zero => simpa using h'
  | succ k ih =>
    refine EvenBott.signedSpace (n := n + 2 * k) (by omega) ?_ ?_
    · rcases neg_one_pow_eq_or ℂ (k + 1) with h1 | h1 <;> rcases hε with rfl | rfl <;> simp [h1]
    · rwa [pow_succ, mul_neg_one, neg_mul, neg_neg]

end TopComb
