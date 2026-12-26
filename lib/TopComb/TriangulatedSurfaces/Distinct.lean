module

public import TopComb.TriangulatedSurfaces.NormalForm
public import TopComb.TriangulatedSurfaces.WordGroup
public import TopComb.Manifold.TopologicalSurface.SphereDisk
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TauCeti.GroupTheory.SurfaceGroup.Abelianization

/-!
# The normal forms are different surfaces

* `TopComb.TriangulatedSurfaces.nonempty_homeomorph_sphere`: the polygon with the word `a a⁻¹` is
  the sphere.
* `TopComb.TriangulatedSurfaces.nonempty_fundamentalGroup_orientable`,
  `TopComb.TriangulatedSurfaces.nonempty_fundamentalGroup_nonorientable`: **the fundamental groups
  of the normal forms are the surface groups** `⟨a₁, b₁, … | [a₁, b₁] ⋯ [a_g, b_g]⟩` and
  `⟨c₁, …, c_k | c₁² ⋯ c_k²⟩`.
* `TopComb.TriangulatedSurfaces.SurfaceType.finiteCWType_word`,
  `TopComb.TriangulatedSurfaces.SurfaceType.eulerChar_word`: the Euler characteristics of the normal
  forms are `2 - 2 g` and `2 - k`.
* `TopComb.TriangulatedSurfaces.SurfaceType.eq_of_homeomorph`: **normal forms of different types are
  not homeomorphic.** The Euler characteristic distinguishes the orientable surfaces from each other
  and the nonorientable ones from each other, and the abelianized fundamental group of a
  nonorientable surface has torsion.
-/

@[expose] public section

open Set Topology Function TopComb.Surface TauCeti

noncomputable section

namespace TopComb.TriangulatedSurfaces

/-! ### The sphere -/

/-- The polygon with the word `a a⁻¹` is the sphere. -/
theorem nonempty_homeomorph_sphere : Nonempty (WordSpace [(0, true), (0, false)] ≃ₜ
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let W : Word :=
    { N := 2
      pos := by norm_num
      pair := fun k => 1 - k
      inv := fun _ => true
      pair_lt := fun k hk => by omega
      pair_pair := fun k hk => by omega
      inv_pair := fun _ _ => rfl }
  obtain ⟨e⟩ := Word.nonempty_homeomorph_sphere (W := W) rfl rfl rfl
  have h : ∀ k a s, [((0 : ℕ), true), (0, false)][k]? = some (a, s) → k < 2 ∧ s = decide (k = 0) :=
    fun k a s h => by
      rcases k with - | - | k
      · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
        simp [← h.2]
      · simp only [zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at h
        simp [← h.2]
      · simp at h
  refine ⟨Homeomorph.trans (Homeomorph.symm ?_) e⟩
  refine quotHomeomorphOfMap (fun z : Disk => (⟨(), z⟩ : Σ _ : Unit, Disk))
    (isQuotientMap_of_compact
      (continuous_sigmaMk : Continuous (Sigma.mk (β := fun _ : Unit => Disk) ())) fun ⟨_, z⟩ =>
        ⟨z, rfl⟩) (fun a b hab => ?_) ?_ ?_
  · rw [sigma_mk_injective hab]
    exact .refl _
  · rintro _ _ ⟨k, hk, -, τ, hτ, rfl, rfl⟩
    have hk' : k < 2 := hk
    refine .rel _ _ ⟨(), (), k, 1 - k, 0, decide (k = 0), decide (1 - k = 0), ?_, ?_, ?_, τ, hτ,
      rfl, ?_⟩
    · interval_cases k <;> rfl
    · interval_cases k <;> rfl
    · intro h
      have := congrArg Prod.snd h
      simp only at this
      omega
    · interval_cases k <;> rfl
  · rintro _ _ ⟨⟨⟩, ⟨⟩, k, l, a, s, t, hk, hl, hne, τ, hτ, rfl, rfl⟩
    obtain ⟨h1, rfl⟩ := h _ _ _ hk
    obtain ⟨h2, rfl⟩ := h _ _ _ hl
    have h3 : k ≠ l := fun h => hne (by rw [h])
    refine ⟨_, _, rfl, rfl, .rel _ _ ⟨k, h1, ?_, τ, hτ, rfl, ?_⟩⟩
    · change 1 - k ≠ k
      omega
    · obtain rfl : l = 1 - k := by omega
      interval_cases k <;> rfl

/-! ### The corners of the normal forms -/

section Corners

variable {u : List Letter} {k l a : ℕ}

theorem corner_eq (s : Bool) (hk : u[k]? = some (a, s)) (hl : u[l]? = some (a, !s)) :
    corner u k = corner u (l + 1) ∧ corner u (k + 1) = corner u l := by
  have h0 := side_eq_side hk hl (τ := 0) ⟨le_rfl, zero_le_one⟩
  have h1 := side_eq_side hk hl (τ := 1) ⟨zero_le_one, le_rfl⟩
  cases s <;> simp only [Bool.not_true, Bool.not_false, flipParam_true, flipParam_false, sub_zero,
    sub_self, side_zero, side_one] at h0 h1
  · exact ⟨h1, h0⟩
  · exact ⟨h0, h1⟩

theorem corner_eq' (s : Bool) (hk : u[k]? = some (a, s)) (hl : u[l]? = some (a, s)) :
    corner u k = corner u l ∧ corner u (k + 1) = corner u (l + 1) := by
  have h0 := side_eq_side hk hl (τ := 0) ⟨le_rfl, zero_le_one⟩
  have h1 := side_eq_side hk hl (τ := 1) ⟨zero_le_one, le_rfl⟩
  cases s <;> simp only [Bool.not_true, Bool.not_false, flipParam_true, flipParam_false, sub_zero,
    sub_self, side_zero, side_one] at h0 h1
  · exact ⟨h1, h0⟩
  · exact ⟨h0, h1⟩

theorem length_handleWord (g : ℕ) : ∀ m, (handleWord m g).length = 4 * g := by
  induction g with
  | zero => exact fun _ => rfl
  | succ g ih =>
    intro m
    simp only [handleWord, List.length_append, ih, List.length_cons, List.length_nil]
    ring

theorem length_crosscapWord (k : ℕ) : ∀ m, (crosscapWord m k).length = 2 * k := by
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro m
    simp only [crosscapWord, List.length_append, ih, List.length_cons, List.length_nil]
    ring

theorem getElem?_handleWord (g : ℕ) : ∀ m i, i < g →
    (handleWord m g)[4 * i]? = some (m + 2 * i, true) ∧
      (handleWord m g)[4 * i + 1]? = some (m + 2 * i + 1, true) ∧
      (handleWord m g)[4 * i + 2]? = some (m + 2 * i, false) ∧
      (handleWord m g)[4 * i + 3]? = some (m + 2 * i + 1, false) := by
  induction g with
  | zero => intro m i hi; omega
  | succ g ih =>
    intro m i hi
    rcases i with - | i
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨h0, h1, h2, h3⟩ := ih (m + 2) i (by omega)
      have h4 : 4 * (i + 1) = 4 * i + 4 := by ring
      have h5 : m + 2 * (i + 1) = m + 2 + 2 * i := by ring
      rw [h4, h5]
      exact ⟨h0, h1, h2, h3⟩

theorem getElem?_crosscapWord (k : ℕ) : ∀ m i, i < k →
    (crosscapWord m k)[2 * i]? = some (m + i, true) ∧
      (crosscapWord m k)[2 * i + 1]? = some (m + i, true) := by
  induction k with
  | zero => intro m i hi; omega
  | succ k ih =>
    intro m i hi
    rcases i with - | i
    · exact ⟨rfl, rfl⟩
    · obtain ⟨h0, h1⟩ := ih (m + 1) i (by omega)
      have h4 : 2 * (i + 1) = 2 * i + 2 := by ring
      have h5 : m + (i + 1) = m + 1 + i := by ring
      rw [h4, h5]
      exact ⟨h0, h1⟩

/-- All corners of the polygon with `g` handles are glued to one point. -/
theorem corner_handleWord {g : ℕ} (hk : k < 4 * g) :
    corner (handleWord 0 g) k = corner (handleWord 0 g) 0 := by
  have key : ∀ i < g, corner (handleWord 0 g) (4 * i + 1) = corner (handleWord 0 g) (4 * i) ∧
      corner (handleWord 0 g) (4 * i + 2) = corner (handleWord 0 g) (4 * i) ∧
      corner (handleWord 0 g) (4 * i + 3) = corner (handleWord 0 g) (4 * i) ∧
      corner (handleWord 0 g) (4 * i + 4) = corner (handleWord 0 g) (4 * i) := fun i hi => by
    obtain ⟨h0, h1, h2, h3⟩ := getElem?_handleWord g 0 i hi
    obtain ⟨h4, h5⟩ := corner_eq true h0 h2
    obtain ⟨h6, h7⟩ := corner_eq true h1 h3
    exact ⟨h5.trans (h7.trans h4.symm), h7.trans h4.symm, h4.symm,
      h6.symm.trans (h5.trans (h7.trans h4.symm))⟩
  have h0 : ∀ i ≤ g, corner (handleWord 0 g) (4 * i) = corner (handleWord 0 g) 0 := fun i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih => exact fun hi => (key i hi).2.2.2.trans (ih (by omega))
  obtain ⟨i, j, hj, rfl⟩ : ∃ i j, j < 4 ∧ k = 4 * i + j := ⟨k / 4, k % 4, by omega, by omega⟩
  obtain ⟨h1, h2, h3, -⟩ := key i (by omega)
  have h4 := h0 i (by omega)
  interval_cases j
  · exact h4
  · exact h1.trans h4
  · exact h2.trans h4
  · exact h3.trans h4

/-- All corners of the polygon with `n` crosscaps are glued to one point. -/
theorem corner_crosscapWord {n : ℕ} (hk : k < 2 * n) :
    corner (crosscapWord 0 n) k = corner (crosscapWord 0 n) 0 := by
  have key : ∀ i < n, corner (crosscapWord 0 n) (2 * i + 1) = corner (crosscapWord 0 n) (2 * i) ∧
      corner (crosscapWord 0 n) (2 * i + 2) = corner (crosscapWord 0 n) (2 * i) := fun i hi => by
    obtain ⟨h0, h1⟩ := getElem?_crosscapWord n 0 i hi
    obtain ⟨h4, h5⟩ := corner_eq' true h0 h1
    exact ⟨h4.symm, h5.symm.trans h4.symm⟩
  have h0 : ∀ i ≤ n, corner (crosscapWord 0 n) (2 * i) = corner (crosscapWord 0 n) 0 :=
    fun i => by
      induction i with
      | zero => exact fun _ => rfl
      | succ i ih => exact fun hi => (key i hi).2.trans (ih (by omega))
  obtain ⟨i, j, hj, rfl⟩ : ∃ i j, j < 2 ∧ k = 2 * i + j := ⟨k / 2, k % 2, by omega, by omega⟩
  have h4 := h0 i (by omega)
  interval_cases j
  · exact h4
  · exact (key i (by omega)).1.trans h4

end Corners

/-! ### The words in the generators of the surface groups -/

section Generators

/-- The word `a₁ b₁ a₁⁻¹ b₁⁻¹ ⋯` in the generators of the orientable surface group. -/
def orientableLetters (g : ℕ) : List (SurfaceGroup.OrientableGenerator g 0 × Bool) :=
  (List.ofFn fun i : Fin g => [(.a i, true), (.b i, true), (.a i, false), (.b i, false)]).flatten

/-- The word `c₁ c₁ c₂ c₂ ⋯` in the generators of the nonorientable surface group. -/
def nonorientableLetters (k : ℕ) : List (SurfaceGroup.NonorientableGenerator k 0 × Bool) :=
  (List.ofFn fun i : Fin k => [(.c i, true), (.c i, true)]).flatten

/-- The names of the generators of the orientable surface group. -/
def orientableName {g : ℕ} : SurfaceGroup.OrientableGenerator g 0 → ℕ
  | .a i => 2 * i
  | .b i => 2 * i + 1
  | .peripheral j => j.elim0

/-- The names of the generators of the nonorientable surface group. -/
def nonorientableName {k : ℕ} : SurfaceGroup.NonorientableGenerator k 0 → ℕ
  | .c i => i
  | .peripheral j => j.elim0

theorem injective_orientableName {g : ℕ} : Injective (orientableName (g := g)) := by
  rintro (i | i | j) (i' | i' | j') h
  · exact congrArg _ (Fin.ext (by simp only [orientableName] at h; omega))
  · simp only [orientableName] at h; omega
  · exact j'.elim0
  · simp only [orientableName] at h; omega
  · exact congrArg _ (Fin.ext (by simp only [orientableName] at h; omega))
  · exact j'.elim0
  · exact j.elim0
  · exact j.elim0
  · exact j.elim0

theorem injective_nonorientableName {k : ℕ} : Injective (nonorientableName (k := k)) := by
  rintro (i | j) (i' | j') h
  · exact congrArg _ (Fin.ext h)
  · exact j'.elim0
  · exact j.elim0
  · exact j.elim0

theorem handleWord_eq (g : ℕ) : ∀ m, handleWord m g = (List.ofFn fun i : Fin g =>
    [(m + 2 * (i : ℕ), true), (m + 2 * i + 1, true), (m + 2 * i, false),
      (m + 2 * i + 1, false)]).flatten := by
  induction g with
  | zero => exact fun _ => rfl
  | succ g ih =>
    intro m
    rw [handleWord, ih, List.ofFn_succ, List.flatten_cons]
    have h : ∀ i : ℕ, m + 2 * (i + 1) = m + 2 + 2 * i := fun i => by ring
    simp [h]

theorem crosscapWord_eq (k : ℕ) : ∀ m, crosscapWord m k = (List.ofFn fun i : Fin k =>
    [(m + (i : ℕ), true), (m + i, true)]).flatten := by
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro m
    rw [crosscapWord, ih, List.ofFn_succ, List.flatten_cons]
    have h : ∀ i : ℕ, m + (i + 1) = m + 1 + i := fun i => by ring
    refine congrArg₂ _ rfl (congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_)))
    rw [Fin.val_succ, ← h]

theorem nameWord_orientable (g : ℕ) :
    nameWord orientableName (orientableLetters g) = handleWord 0 g := by
  rw [handleWord_eq, nameWord, orientableLetters, List.map_flatten, List.map_ofFn]
  congr 2
  ext1 i
  simp [orientableName]

theorem nameWord_nonorientable (k : ℕ) :
    nameWord nonorientableName (nonorientableLetters k) = crosscapWord 0 k := by
  rw [crosscapWord_eq, nameWord, nonorientableLetters, List.map_flatten, List.map_ofFn]
  congr 2
  ext1 i
  simp [nonorientableName]

theorem mk_flatten {S : Type*} (L : List (List (S × Bool))) :
    FreeGroup.mk L.flatten = (L.map FreeGroup.mk).prod := by
  induction L with
  | nil => rfl
  | cons x L ih => rw [List.flatten_cons, List.map_cons, List.prod_cons, ← ih, FreeGroup.mul_mk]

theorem mk_orientableLetters (g : ℕ) :
    invertGenerators _ (FreeGroup.mk (orientableLetters g)) =
      SurfaceGroup.orientableRelator g 0 := by
  rw [invertGenerators_mk, orientableLetters, List.map_flatten, List.map_ofFn, mk_flatten,
    List.map_ofFn, SurfaceGroup.orientableRelator_def, SurfaceGroup.orientableWord_def,
    List.ofFn_zero, List.prod_nil, mul_one]
  congr 2

theorem mk_nonorientableLetters (k : ℕ) :
    FreeGroup.mk (nonorientableLetters k) = SurfaceGroup.nonorientableRelator k 0 := by
  rw [nonorientableLetters, mk_flatten, List.map_ofFn, SurfaceGroup.nonorientableRelator_def,
    SurfaceGroup.nonorientableWord_def, List.ofFn_zero, List.prod_nil, mul_one]
  congr 2

theorem card_orientableGenerator (g : ℕ) :
    Nat.card (SurfaceGroup.OrientableGenerator g 0) = 2 * g := by
  rw [Nat.card_congr (SurfaceGroup.OrientableGenerator.equivSum g 0)]
  simp
  ring

theorem card_nonorientableGenerator (k : ℕ) :
    Nat.card (SurfaceGroup.NonorientableGenerator k 0) = k := by
  rw [Nat.card_congr (SurfaceGroup.NonorientableGenerator.equivSum k 0)]
  simp

theorem exists_mem_orientableLetters {g : ℕ} (s : SurfaceGroup.OrientableGenerator g 0) :
    ∃ b, (s, b) ∈ orientableLetters g := by
  refine ⟨true, List.mem_flatten.2 ?_⟩
  rcases s with i | i | j
  · exact ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, by simp⟩
  · exact ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, by simp⟩
  · exact j.elim0

theorem exists_mem_nonorientableLetters {k : ℕ} (s : SurfaceGroup.NonorientableGenerator k 0) :
    ∃ b, (s, b) ∈ nonorientableLetters k := by
  refine ⟨true, List.mem_flatten.2 ?_⟩
  rcases s with i | j
  · exact ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, by simp⟩
  · exact j.elim0

theorem length_orientableLetters (g : ℕ) : (orientableLetters g).length = 4 * g := by
  rw [← length_nameWord orientableName, nameWord_orientable, length_handleWord]

theorem length_nonorientableLetters (k : ℕ) : (nonorientableLetters k).length = 2 * k := by
  rw [← length_nameWord nonorientableName, nameWord_nonorientable, length_crosscapWord]

end Generators

/-! ### Fundamental groups and Euler characteristics -/

/-- The invariants of a polygon with one vertex. -/
theorem invariants_of_eq {S : Type} [Finite S] {x : List (S × Bool)} {ν : S → ℕ}
    (hν : Injective ν) (hS : ∀ s, ∃ b, (s, b) ∈ x) (hx : 0 < x.length) {u : List Letter}
    (hu : nameWord ν x = u) (hc : ∀ k < x.length, corner u k = corner u 0) :
    (∀ p : WordSpace u, Nonempty (FundamentalGroup (WordSpace u) p ≃*
      PresentedGroup {FreeGroup.mk x})) ∧
      ∃ _ : FiniteCWType (WordSpace u), TauCeti.eulerChar (WordSpace u) = 2 - Nat.card S := by
  subst hu
  have := finiteCWType_nameWord hν hS hx hc
  exact ⟨nonempty_fundamentalGroup_mulEquiv hν hS hx hc, this, eulerChar_nameWord hν hS hx hc⟩

/-- The fundamental group of the orientable surface of genus `g` is the surface group
`⟨a₁, b₁, …, a_g, b_g | [a₁, b₁] ⋯ [a_g, b_g]⟩`. -/
theorem nonempty_fundamentalGroup_orientable (g : ℕ)
    (p : WordSpace (SurfaceType.orientable g).word) :
    Nonempty (FundamentalGroup (WordSpace (SurfaceType.orientable g).word) p ≃*
      SurfaceGroup.Orientable g 0) := by
  rcases g with - | g
  · obtain ⟨e⟩ := nonempty_homeomorph_sphere
    have := simplyConnectedSpace_sphere_euclideanSpace (n := 2) le_rfl
    have h1 : Subsingleton (FundamentalGroup (WordSpace (SurfaceType.orientable 0).word) p) :=
      (FundamentalGroup.homeomorphMulEquiv e p).toEquiv.subsingleton
    have h2 : Subsingleton (SurfaceGroup.Orientable 0 0) := by
      refine ⟨fun a b => ?_⟩
      have h : (MonoidHom.id _ : SurfaceGroup.Orientable 0 0 →* SurfaceGroup.Orientable 0 0) = 1 :=
        SurfaceGroup.Orientable.hom_ext (fun i => i.elim0) (fun i => i.elim0) fun i => i.elim0
      exact (DFunLike.congr_fun h a).trans (DFunLike.congr_fun h b).symm
    exact ⟨{ toFun := fun _ => 1, invFun := fun _ => 1, left_inv := fun _ => Subsingleton.elim _ _,
             right_inv := fun _ => Subsingleton.elim _ _, map_mul' := fun _ _ => (mul_one _).symm }⟩
  · obtain ⟨e⟩ := (invariants_of_eq injective_orientableName exists_mem_orientableLetters
      (by rw [length_orientableLetters]; omega) (nameWord_orientable (g + 1)) fun k hk =>
        corner_handleWord (by rwa [length_orientableLetters] at hk)).1 p
    obtain ⟨e'⟩ := nonempty_presentedGroup_mulEquiv (invertGenerators _)
      (.inl (mk_orientableLetters (g + 1)))
    exact ⟨e.trans e'⟩

/-- The fundamental group of the nonorientable surface with `k + 1` crosscaps is the surface group
`⟨c₀, …, c_k | c₀² ⋯ c_k²⟩`. -/
theorem nonempty_fundamentalGroup_nonorientable (k : ℕ)
    (p : WordSpace (SurfaceType.nonorientable k).word) :
    Nonempty (FundamentalGroup (WordSpace (SurfaceType.nonorientable k).word) p ≃*
      SurfaceGroup.Nonorientable (k + 1) 0) := by
  obtain ⟨e⟩ := (invariants_of_eq injective_nonorientableName exists_mem_nonorientableLetters
    (by rw [length_nonorientableLetters]; omega) (nameWord_nonorientable (k + 1)) fun k hk =>
      corner_crosscapWord (by rwa [length_nonorientableLetters] at hk)).1 p
  rw [mk_nonorientableLetters] at e
  exact ⟨e⟩

namespace SurfaceType

theorem finiteCWType_and_eulerChar (t : SurfaceType) :
    ∃ _ : FiniteCWType (WordSpace t.word), TauCeti.eulerChar (WordSpace t.word) = t.eulerChar := by
  rcases t with (- | g) | k
  · obtain ⟨e⟩ := nonempty_homeomorph_sphere
    have h1 : FiniteCWType (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := inferInstance
    refine ⟨e.finiteCWType, ?_⟩
    have := e.finiteCWType
    refine e.eulerChar_eq.trans ((eulerChar_sphere (n := 2) (by simp)).trans ?_)
    simp [SurfaceType.eulerChar]
  · obtain ⟨h1, h2⟩ := (invariants_of_eq injective_orientableName exists_mem_orientableLetters
      (by rw [length_orientableLetters]; omega) (nameWord_orientable (g + 1)) fun k hk =>
        corner_handleWord (by rwa [length_orientableLetters] at hk)).2
    refine ⟨h1, h2.trans ?_⟩
    rw [card_orientableGenerator, SurfaceType.eulerChar]
    push_cast
    ring
  · obtain ⟨h1, h2⟩ := (invariants_of_eq injective_nonorientableName
      exists_mem_nonorientableLetters (by rw [length_nonorientableLetters]; omega)
      (nameWord_nonorientable (k + 1)) fun k hk =>
        corner_crosscapWord (by rwa [length_nonorientableLetters] at hk)).2
    refine ⟨h1, h2.trans ?_⟩
    rw [card_nonorientableGenerator, SurfaceType.eulerChar]
    push_cast
    ring

instance finiteCWType_word (t : SurfaceType) : FiniteCWType (WordSpace t.word) :=
  t.finiteCWType_and_eulerChar.1

/-- **The Euler characteristics of the normal forms** are `2 - 2 g` for the orientable surface of
genus `g` and `2 - k` for the nonorientable surface with `k` crosscaps. -/
theorem eulerChar_word (t : SurfaceType) :
    TauCeti.eulerChar (WordSpace t.word) = t.eulerChar :=
  t.finiteCWType_and_eulerChar.2

/-- **Normal forms of different types are not homeomorphic.** -/
theorem eq_of_homeomorph {s t : SurfaceType} (e : WordSpace s.word ≃ₜ WordSpace t.word) :
    s = t := by
  have key : ∀ g k, (WordSpace (orientable g).word ≃ₜ WordSpace (nonorientable k).word) → False :=
    fun g k e => by
      obtain ⟨p⟩ : Nonempty (WordSpace (orientable g).word) := inferInstance
      obtain ⟨e1⟩ := nonempty_fundamentalGroup_orientable g p
      obtain ⟨e2⟩ := nonempty_fundamentalGroup_nonorientable k (e p)
      exact (SurfaceGroup.isEmpty_nonorientable_succ_zero_mulEquiv_orientable_zero k g).false
        ((e2.symm.trans (FundamentalGroup.homeomorphMulEquiv e p).symm).trans e1)
  refine ext_of_eulerChar ?_ ?_
  · rcases s with g | k <;> rcases t with g' | k'
    · exact Iff.rfl
    · exact (key g k' e).elim
    · exact (key g' k e.symm).elim
    · exact Iff.rfl
  · rw [← eulerChar_word, ← eulerChar_word]
    exact e.eulerChar_eq

end SurfaceType

end TopComb.TriangulatedSurfaces
