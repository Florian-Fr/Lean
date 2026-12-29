module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import TopComb.GraphAsymptotics.AcyclicCover
public import TopComb.GraphAsymptotics.GrowthScale
public import TopComb.GraphAsymptotics.VertexCone

/-!
# The homology of iterated cones of a letter module

Let `l` be a list of vertices with data for cones (`TopComb.GraphAsymptotics.ConeDatum`), and let
`M` be a letter module. The letter module `Tor_p(M)`, here `coneTor l p` applied to `M`, is the
homology in degree `p` of the iterated cone of `M`, where `M` is a chain complex in degree zero.
These letter modules take the place of the torsion groups in Sections 2 and 6 of arXiv:2510.00201.

## Main definitions

* `TopComb.GraphAsymptotics.letterDim M c`: the dimension of the space `M(c)`.
* `TopComb.GraphAsymptotics.HasSmallDim G d M`: the dimension of `M(c)`, as a function of `c`, is
  small for the growth scale `G` and the exponent `d`.
* `TopComb.GraphAsymptotics.coneTor`: the functors `Tor_p`.

## Main results

* `TopComb.GraphAsymptotics.isZero_homology_iteratedCone`,
  `TopComb.GraphAsymptotics.isZero_homology_iteratedCone_of_lt`: vanishing of the homology of
  iterated cones in low degrees and in high degrees.
* `TopComb.GraphAsymptotics.coneTor_exact₁`, `TopComb.GraphAsymptotics.coneTor_exact₂`,
  `TopComb.GraphAsymptotics.coneTor_exact₃`, `TopComb.GraphAsymptotics.epi_coneTor_zero_map`: **the
  long exact sequence for a short exact sequence of letter modules**, with the bounds
  `TopComb.GraphAsymptotics.letterDim_coneTor_le₁`, `…₂`, `…₃` for the dimensions.
* `TopComb.GraphAsymptotics.isZero_coneTor`: `Tor_p = 0` if `p` is larger than the length of `l`.
* `TopComb.GraphAsymptotics.shortExact_coneTor_cons`: **one more vertex.** The letter module
  `Tor_{p+1}` for `v :: l` is an extension of the kernel of the vertex map on `Tor_p` by the
  cokernel of the vertex map on `Tor_{p+1}`.
* `TopComb.GraphAsymptotics.HasSmallDim.coneTor`: the functors `Tor_p` preserve small dimensions.
* `TopComb.GraphAsymptotics.letterDim_coneTor_biproduct`: direct sums.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Sections 2 and 6.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Module HomologicalComplex
open scoped Classical

universe u

namespace TopComb.GraphAsymptotics

variable {X : Type u} [Fintype X] {I : Type} {F : Type u} [Field F]

/-! ### Dimensions of letter modules -/

section LetterDim

/-- The dimension of the space `M(c)` of a letter module. -/
def letterDim (M : LetterModule X I F) (c : LetterContent X I) : ℕ := finrank F (M.obj c)

/-- **Small dimensions** for a growth scale `G`: the dimension of `M(c)`, as a function of the
multiset `c` of labels, lies in `o(scale d)`. For `factorialScale I` this means that on the finite
sets `c` of `k` labels the dimension lies in `o(k ^ d * k!)`. -/
def HasSmallDim (G : GrowthScale I) (d : ℕ) (M : LetterModule X I F) : Prop :=
  G.IsSmall d fun c => letterDim M ⟨c⟩

/-- The small dimensions for the scale `factorialScale I`. -/
theorem hasSmallDim_factorialScale_iff {d : ℕ} {M : LetterModule X I F} :
    HasSmallDim (factorialScale I) d M ↔ IsSmall d fun c : Finset I => letterDim M ⟨c.val⟩ :=
  isSmall_factorialScale_iff

variable {G : GrowthScale I} {M N : LetterModule X I F} {S : ShortComplex (LetterModule X I F)}
  {c : LetterContent X I}

theorem letterDim_congr (e : M ≅ N) (c : LetterContent X I) : letterDim M c = letterDim N c :=
  (((evaluation _ _).obj c).mapIso e).toLinearEquiv.finrank_eq

theorem subsingleton_obj_of_isZero (h : IsZero M) (c : LetterContent X I) :
    Subsingleton (M.obj c) :=
  ModuleCat.isZero_iff_subsingleton.1 (((evaluation _ _).obj c).map_isZero h)

theorem letterDim_eq_zero (h : IsZero M) (c : LetterContent X I) : letterDim M c = 0 :=
  have := subsingleton_obj_of_isZero h c
  finrank_zero_of_subsingleton (R := F) (M := M.obj c)

theorem finiteDimensional_of_isZero (h : IsZero M) (c : LetterContent X I) :
    FiniteDimensional F (M.obj c) :=
  have := subsingleton_obj_of_isZero h c
  Module.Finite.of_finite

theorem finiteDimensional_of_iso (e : M ≅ N) (c : LetterContent X I)
    [FiniteDimensional F (M.obj c)] : FiniteDimensional F (N.obj c) :=
  let f : M.obj c ≃ₗ[F] N.obj c := (((evaluation _ _).obj c).mapIso e).toLinearEquiv
  Module.Finite.equiv f

theorem surjective_app (f : M ⟶ N) [Epi f] (c : LetterContent X I) :
    Function.Surjective (f.app c).hom :=
  (ModuleCat.epi_iff_surjective _).1 (inferInstanceAs (Epi (((evaluation _ _).obj c).map f)))

theorem injective_app (f : M ⟶ N) [Mono f] (c : LetterContent X I) :
    Function.Injective (f.app c).hom :=
  (ModuleCat.mono_iff_injective _).1 (inferInstanceAs (Mono (((evaluation _ _).obj c).map f)))

theorem finiteDimensional_of_exact (hS : S.Exact) (c : LetterContent X I)
    [FiniteDimensional F (S.X₁.obj c)] [FiniteDimensional F (S.X₃.obj c)] :
    FiniteDimensional F (S.X₂.obj c) :=
  (finrank_range_add_range (f := (S.f.app c).hom) (g := (S.g.app c).hom)
    (function_exact_app hS c)).1

theorem letterDim_le_of_exact (hS : S.Exact) (c : LetterContent X I)
    [FiniteDimensional F (S.X₁.obj c)] [FiniteDimensional F (S.X₃.obj c)] :
    letterDim S.X₂ c ≤ letterDim S.X₁ c + letterDim S.X₃ c :=
  finrank_le_add_of_exact (f := (S.f.app c).hom) (g := (S.g.app c).hom) (function_exact_app hS c)

theorem letterDim_le_of_epi (f : M ⟶ N) [Epi f] (c : LetterContent X I)
    [FiniteDimensional F (M.obj c)] : letterDim N c ≤ letterDim M c :=
  LinearMap.finrank_le_finrank_of_surjective (surjective_app f c)

theorem HasSmallDim.of_exact {d : ℕ} (hS : S.Exact) [∀ c, FiniteDimensional F (S.X₁.obj c)]
    [∀ c, FiniteDimensional F (S.X₃.obj c)] (h₁ : HasSmallDim G d S.X₁)
    (h₃ : HasSmallDim G d S.X₃) : HasSmallDim G d S.X₂ :=
  (h₁.add h₃).mono fun _ => letterDim_le_of_exact hS _

theorem HasSmallDim.of_epi {d : ℕ} (f : M ⟶ N) [Epi f] [∀ c, FiniteDimensional F (M.obj c)]
    (h : HasSmallDim G d M) : HasSmallDim G d N :=
  GrowthScale.IsSmall.mono h fun _ => letterDim_le_of_epi f _

theorem HasSmallDim.of_isZero {d : ℕ} (h : IsZero M) : HasSmallDim G d M :=
  GrowthScale.IsSmall.zero.mono fun _ => (letterDim_eq_zero h _).le

/-- The source `M(1) ^ K` of the vertex map has small dimensions if `M` has. -/
theorem HasSmallDim.vertexSource {d : ℕ} (v : ConeDatum X) [∀ c, FiniteDimensional F (M.obj c)]
    (h : HasSmallDim G d M) : HasSmallDim G d ((vertexSource v).obj M) := by
  refine (GrowthScale.IsSmall.shift h).const_mul (Fintype.card v.index) |>.mono fun c => ?_
  refine ((finrank_vertexSource v M ⟨c⟩).trans ?_).le
  simp only [letterDim]

end LetterDim

/-! ### The homology of iterated cones -/

section Vanishing

variable {G : GrowthScale I} {C : ChainComplex (LetterModule X I F) ℕ} {n : ℕ}

theorem isZero_homology_vertexCone (v : ConeDatum X) (h : ∀ j < n, IsZero (C.homology j)) :
    ∀ j < n, IsZero (((vertexCone v).obj C).homology j) := fun j hj => by
  cases j with
  | zero =>
    have := epi_natConeι_zero (vertexMap v) C
    exact IsZero.of_epi (natConeι (vertexMap v) C 0) ((killEnds v.ends).map_isZero (h 0 hj))
  | succ j =>
    exact (natCone_exact₃ (vertexMap v) C j).isZero_of_both_zeros
      (((killEnds v.ends).map_isZero (h (j + 1) hj)).eq_zero_of_src _)
      (((vertexSource v).map_isZero (h j (by omega))).eq_zero_of_tgt _)

/-- **Vanishing in low degrees**: if the homology of `C` is zero in the degrees below `n`, then so
is the homology of the iterated cone. -/
theorem isZero_homology_iteratedCone (l : List (ConeDatum X)) (h : ∀ j < n, IsZero (C.homology j)) :
    ∀ j < n, IsZero (((iteratedCone l).obj C).homology j) := by
  induction l with
  | nil => exact h
  | cons v l ih => exact isZero_homology_vertexCone v ih

/-- The iterated cone of an acyclic complex is acyclic. -/
theorem acyclic_iteratedCone (l : List (ConeDatum X)) (h : C.Acyclic) :
    ((iteratedCone l).obj C).Acyclic := fun i => (exactAt_iff_isZero_homology _ _).2
  (isZero_homology_iteratedCone (n := i + 1) l
    (fun j _ => (exactAt_iff_isZero_homology _ _).1 (h j)) i (Nat.lt_succ_self i))

/-- **Vanishing in high degrees**: if the homology of `C` is zero in the degrees above `n`, then the
homology of the iterated cone for a list of length `r` is zero in the degrees above `n + r`. -/
theorem isZero_homology_iteratedCone_of_lt (l : List (ConeDatum X))
    (h : ∀ j, n < j → IsZero (C.homology j)) :
    ∀ j, n + l.length < j → IsZero (((iteratedCone l).obj C).homology j) := by
  induction l with
  | nil => exact h
  | cons v l ih =>
    intro j hj
    rw [List.length_cons] at hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact (natCone_exact₃ (vertexMap v) _ i).isZero_of_both_zeros
      (((killEnds v.ends).map_isZero (ih (i + 1) (by omega))).eq_zero_of_src _)
      (((vertexSource v).map_isZero (ih i (by omega))).eq_zero_of_tgt _)

instance finite_homology_iteratedCone (l : List (ConeDatum X))
    [h : ∀ i c, FiniteDimensional F ((C.homology i).obj c)] (i : ℕ) (c : LetterContent X I) :
    FiniteDimensional F ((((iteratedCone l).obj C).homology i).obj c) := by
  induction l generalizing i c with
  | nil => exact h i c
  | cons v l ih => exact finite_homology_vertexCone v _ i c

/-- **Growth of the homology of iterated cones**: if the dimensions of the homology of `C` are small
in every degree, then so are those of the homology of the iterated cone. -/
theorem HasSmallDim.homology_iteratedCone {d : ℕ} (l : List (ConeDatum X))
    [∀ i c, FiniteDimensional F ((C.homology i).obj c)] (h : ∀ i, HasSmallDim G d (C.homology i))
    (i : ℕ) : HasSmallDim G d (((iteratedCone l).obj C).homology i) := by
  induction l generalizing i with
  | nil => exact h i
  | cons v l ih =>
    cases i with
    | zero =>
      exact @HasSmallDim.of_epi _ _ _ _ _ _ _ _ d
        (natConeι (vertexMap v) ((iteratedCone l).obj C) 0)
        (epi_natConeι_zero (vertexMap v) _) (fun c => finite_homology_iteratedCone l 0 c) (ih 0)
    | succ i =>
      exact .of_exact (natCone_exact₃ (vertexMap v) ((iteratedCone l).obj C) i) (ih (i + 1))
        ((ih i).vertexSource v)

end Vanishing

/-! ### The functors `Tor_p` -/

/-- **The homology of the iterated cone of a letter module** in degree `p`. The letter module is a
chain complex in degree zero. -/
def coneTor (l : List (ConeDatum X)) (p : ℕ) : LetterModule X I F ⥤ LetterModule X I F :=
  ChainComplex.single₀ _ ⋙ iteratedCone l ⋙ homologyFunctor _ _ p

variable (l : List (ConeDatum X)) {p : ℕ}

instance : (coneTor (I := I) (F := F) l p).Additive :=
  inferInstanceAs (ChainComplex.single₀ _ ⋙ iteratedCone l ⋙ homologyFunctor _ _ p).Additive

section Single

variable {G : GrowthScale I} {M : LetterModule X I F}

theorem isZero_homology_single₀ {j : ℕ} (hj : 0 < j) (M : LetterModule X I F) :
    IsZero (((ChainComplex.single₀ (LetterModule X I F)).obj M).homology j) :=
  isZero_single_obj_homology _ _ _ _ hj.ne'

instance finite_homology_single₀ [∀ c, FiniteDimensional F (M.obj c)] (i : ℕ)
    (c : LetterContent X I) :
    FiniteDimensional F ((((ChainComplex.single₀ _).obj M).homology i).obj c) := by
  cases i with
  | zero => exact finiteDimensional_of_iso (singleObjHomologySelfIso (.down ℕ) 0 M).symm c
  | succ i => exact finiteDimensional_of_isZero (isZero_homology_single₀ i.succ_pos M) c

instance finite_coneTor [∀ c, FiniteDimensional F (M.obj c)] (c : LetterContent X I) :
    FiniteDimensional F (((coneTor l p).obj M).obj c) :=
  finite_homology_iteratedCone (C := (ChainComplex.single₀ _).obj M) l p c

/-- `Tor_p = 0` if `p` is larger than the number of vertices. -/
theorem isZero_coneTor (hp : l.length < p) (M : LetterModule X I F) :
    IsZero ((coneTor l p).obj M) :=
  isZero_homology_iteratedCone_of_lt (n := 0) l (fun _ hj => isZero_homology_single₀ hj M) p
    (by omega)

/-- For the empty list, `Tor_0` is the identity. -/
def coneTorNilIso (M : LetterModule X I F) : (coneTor [] 0).obj M ≅ M :=
  singleObjHomologySelfIso (.down ℕ) 0 M

/-- **Growth**: if the dimensions of `M` are small, then so are those of `Tor_p(M)`. -/
theorem HasSmallDim.coneTor {d : ℕ} [∀ c, FiniteDimensional F (M.obj c)] (h : HasSmallDim G d M)
    (l : List (ConeDatum X)) (p : ℕ) : HasSmallDim G d ((coneTor l p).obj M) := by
  refine HasSmallDim.homology_iteratedCone (C := (ChainComplex.single₀ _).obj M) l (fun i => ?_) p
  cases i with
  | zero =>
    exact GrowthScale.IsSmall.mono h fun c =>
      (letterDim_congr (singleObjHomologySelfIso (.down ℕ) 0 M) _).le
  | succ i => exact .of_isZero (isZero_homology_single₀ i.succ_pos M)

end Single

/-! ### The long exact sequence -/

section Exact

variable {S : ShortComplex (LetterModule X I F)} (hS : S.ShortExact)

/-- The iterated cones of a short exact sequence of letter modules form a short exact sequence. -/
theorem shortExact_iteratedCone_single₀ (hS : S.ShortExact) :
    (S.map (ChainComplex.single₀ _ ⋙ iteratedCone l)).ShortExact :=
  shortExact_iteratedCone l (hS.map_of_exact (ChainComplex.single₀ _))

/-- The connecting morphism `Tor_{p+1}(M₃) ⟶ Tor_p(M₁)` of a short exact sequence. -/
def coneTorδ (hS : S.ShortExact) (p : ℕ) : (coneTor l (p + 1)).obj S.X₃ ⟶ (coneTor l p).obj S.X₁ :=
  (shortExact_iteratedCone_single₀ l hS).δ (p + 1) p rfl

include hS

/-- **The long exact sequence**, exactness at `Tor_p(M₁)`. -/
theorem coneTor_exact₁ : (ShortComplex.mk (coneTorδ l hS p) ((coneTor l p).map S.f)
    ((shortExact_iteratedCone_single₀ l hS).δ_comp (p + 1) p rfl)).Exact :=
  (shortExact_iteratedCone_single₀ l hS).homology_exact₁ (p + 1) p rfl

/-- **The long exact sequence**, exactness at `Tor_p(M₂)`. -/
theorem coneTor_exact₂ : (S.map (coneTor l p)).Exact :=
  (shortExact_iteratedCone_single₀ l hS).homology_exact₂ p

/-- **The long exact sequence**, exactness at `Tor_{p+1}(M₃)`. -/
theorem coneTor_exact₃ : (ShortComplex.mk ((coneTor l (p + 1)).map S.g) (coneTorδ l hS p)
    ((shortExact_iteratedCone_single₀ l hS).comp_δ (p + 1) p rfl)).Exact :=
  (shortExact_iteratedCone_single₀ l hS).homology_exact₃ (p + 1) p rfl

section Bounds

variable [∀ c, FiniteDimensional F (S.X₁.obj c)] [∀ c, FiniteDimensional F (S.X₂.obj c)]
  [∀ c, FiniteDimensional F (S.X₃.obj c)]

omit [∀ c, FiniteDimensional F (S.X₁.obj c)] in
theorem letterDim_coneTor_le₁ (c : LetterContent X I) : letterDim ((coneTor l p).obj S.X₁) c ≤
    letterDim ((coneTor l (p + 1)).obj S.X₃) c + letterDim ((coneTor l p).obj S.X₂) c :=
  letterDim_le_of_exact (coneTor_exact₁ l hS) c

omit [∀ c, FiniteDimensional F (S.X₂.obj c)] in
theorem letterDim_coneTor_le₂ (c : LetterContent X I) : letterDim ((coneTor l p).obj S.X₂) c ≤
    letterDim ((coneTor l p).obj S.X₁) c + letterDim ((coneTor l p).obj S.X₃) c :=
  @letterDim_le_of_exact _ _ _ _ _ (S.map (coneTor l p)) (coneTor_exact₂ l hS) c
    (finite_coneTor l c) (finite_coneTor l c)

omit [∀ c, FiniteDimensional F (S.X₃.obj c)] in
theorem letterDim_coneTor_le₃ (c : LetterContent X I) : letterDim ((coneTor l (p + 1)).obj S.X₃) c ≤
    letterDim ((coneTor l (p + 1)).obj S.X₂) c + letterDim ((coneTor l p).obj S.X₁) c :=
  letterDim_le_of_exact (coneTor_exact₃ l hS) c

end Bounds

end Exact

/-! ### One more vertex -/

section FiveTerms

variable {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜] {A B C D E : 𝒜} {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ D}
  {k : D ⟶ E}

theorem cokernelDesc_comp_kernelLift (w₁ : f ≫ g = 0) (w₂ : g ≫ h = 0) (w₃ : h ≫ k = 0) :
    cokernel.desc f g w₁ ≫ kernel.lift k h w₃ = 0 := by
  rw [← cancel_epi (cokernel.π _), ← cancel_mono (kernel.ι _)]
  simp [w₂]

/-- An exact sequence with five terms as a short exact sequence. -/
theorem shortExact_cokernelDesc_kernelLift {w₁ : f ≫ g = 0} {w₂ : g ≫ h = 0} {w₃ : h ≫ k = 0}
    (h₁ : (ShortComplex.mk f g w₁).Exact) (h₂ : (ShortComplex.mk g h w₂).Exact)
    (h₃ : (ShortComplex.mk h k w₃).Exact) : (ShortComplex.mk (cokernel.desc f g w₁)
      (kernel.lift k h w₃) (cokernelDesc_comp_kernelLift w₁ w₂ w₃)).ShortExact := by
  have w : g ≫ kernel.lift k h w₃ = 0 := by rw [← cancel_mono (kernel.ι _)]; simp [w₂]
  let φ : ShortComplex.mk g _ w ⟶ .mk g h w₂ := { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := kernel.ι k }
  let ψ : ShortComplex.mk g _ w ⟶ .mk _ _ (cokernelDesc_comp_kernelLift w₁ w₂ w₃) :=
    { τ₁ := cokernel.π f, τ₂ := 𝟙 _, τ₃ := 𝟙 _ }
  exact { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).1
            ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 h₂)
          mono_f := h₁.mono_cokernelDesc
          epi_g := h₃.epi_kernelLift }

end FiveTerms

section Cons

variable (v : ConeDatum X) (M : LetterModule X I F)

/-- The morphism `Tor_p(M) ⟶ Tor_p'(M)`, where `Tor_p'` is formed with one more vertex `v`. The
letters at `v` act as zero. -/
def coneTorι (p : ℕ) : (killEnds v.ends).obj ((coneTor l p).obj M) ⟶ (coneTor (v :: l) p).obj M :=
  natConeι (vertexMap v) ((iteratedCone l).obj ((ChainComplex.single₀ _).obj M)) p

/-- The morphism `Tor_{p+1}'(M) ⟶ Tor_p(M)(1) ^ K`, where `Tor'` is formed with one more
vertex `v`. -/
def coneTorConsδ (p : ℕ) :
    (coneTor (v :: l) (p + 1)).obj M ⟶ (vertexSource v).obj ((coneTor l p).obj M) :=
  natConeδ (vertexMap v) ((iteratedCone l).obj ((ChainComplex.single₀ _).obj M)) p

@[reassoc (attr := simp)]
theorem coneTorConsδ_comp_vertexMap (p : ℕ) :
    coneTorConsδ l v M p ≫ (vertexMap v).app ((coneTor l p).obj M) = 0 :=
  natConeδ_comp (vertexMap v) _ p

@[reassoc (attr := simp)]
theorem vertexMap_comp_coneTorι (p : ℕ) :
    (vertexMap v).app ((coneTor l p).obj M) ≫ coneTorι l v M p = 0 :=
  comp_natConeι (vertexMap v) _ p

@[reassoc (attr := simp)]
theorem coneTorι_comp_coneTorConsδ (p : ℕ) :
    coneTorι l v M (p + 1) ≫ coneTorConsδ l v M p = 0 := natConeι_comp (vertexMap v) _ p

/-- **One more vertex**, exactness at `Tor_p(M)(1) ^ K`. -/
theorem coneTor_cons_exact₁ (p : ℕ) : (ShortComplex.mk (coneTorConsδ l v M p)
    ((vertexMap v).app ((coneTor l p).obj M)) (by simp)).Exact := natCone_exact₁ _ _ p

/-- **One more vertex**, exactness at `Tor_p(M)`. -/
theorem coneTor_cons_exact₂ (p : ℕ) : (ShortComplex.mk ((vertexMap v).app ((coneTor l p).obj M))
    (coneTorι l v M p) (by simp)).Exact := natCone_exact₂ _ _ p

/-- **One more vertex**, exactness at `Tor_{p+1}'(M)`. -/
theorem coneTor_cons_exact₃ (p : ℕ) : (ShortComplex.mk (coneTorι l v M (p + 1))
    (coneTorConsδ l v M p) (by simp)).Exact := natCone_exact₃ _ _ p

instance epi_coneTorι_zero : Epi (coneTorι l v M 0) := epi_natConeι_zero _ _

/-- **`Tor_0` is an iterated cokernel**: with one more vertex `v`, it is the cokernel of the vertex
map on `Tor_0`. -/
def coneTorConsZeroIso : (coneTor (v :: l) 0).obj M ≅
    cokernel ((vertexMap v).app ((coneTor l 0).obj M)) :=
  (coneTor_cons_exact₂ l v M 0).gIsCokernel.coconePointUniqueUpToIso (colimit.isColimit _)

/-- **One more vertex**: `Tor_{p+1}'(M)` is an extension of the kernel of the vertex map on
`Tor_p(M)` by the cokernel of the vertex map on `Tor_{p+1}(M)`. -/
theorem shortExact_coneTor_cons (p : ℕ) : (ShortComplex.mk
    (cokernel.desc ((vertexMap v).app ((coneTor l (p + 1)).obj M)) (coneTorι l v M (p + 1))
      (vertexMap_comp_coneTorι l v M (p + 1)))
    (kernel.lift ((vertexMap v).app ((coneTor l p).obj M)) (coneTorConsδ l v M p)
      (coneTorConsδ_comp_vertexMap l v M p)) (cokernelDesc_comp_kernelLift _
        (coneTorι_comp_coneTorConsδ l v M p) _)).ShortExact :=
  shortExact_cokernelDesc_kernelLift (coneTor_cons_exact₂ l v M (p + 1))
    (coneTor_cons_exact₃ l v M p) (coneTor_cons_exact₁ l v M p)

variable [∀ c, FiniteDimensional F (M.obj c)] (c : LetterContent X I)

/-- **One more vertex**, the dimensions in positive degrees: the sum of the dimensions of the
cokernel and of the kernel of the vertex map. -/
theorem letterDim_coneTor_cons_succ (p : ℕ) : letterDim ((coneTor (v :: l) (p + 1)).obj M) c =
    finrank F (((coneTor l (p + 1)).obj M).obj c ⧸
      LinearMap.range (vertexLinear v ((coneTor l (p + 1)).obj M) c)) +
    finrank F (LinearMap.ker (vertexLinear v ((coneTor l p).obj M) c)) := by
  have h1 := finrank_homology_vertexCone_succ v
    ((iteratedCone l).obj ((ChainComplex.single₀ _).obj M)) p c
  have h2 := Submodule.finrank_quotient_add_finrank
    (LinearMap.range (vertexLinear v ((coneTor l (p + 1)).obj M) c))
  have h3 := LinearMap.finrank_range_add_finrank_ker (vertexLinear v ((coneTor l p).obj M) c)
  have h4 := finrank_vertexSource v ((coneTor l p).obj M) c
  change letterDim ((coneTor (v :: l) (p + 1)).obj M) c +
    vertexRank v ((coneTor l (p + 1)).obj M) c + vertexRank v ((coneTor l p).obj M) c = _ at h1
  change finrank F (v.index → ShiftModule ((coneTor l p).obj M) c) = _ at h4
  change _ = finrank F (((coneTor l (p + 1)).obj M).obj c) + _ at h1
  rw [vertexRank, vertexRank] at h1
  change _ = _ + Fintype.card v.index * ∑ x ∈ c.content.toFinset,
    finrank F (((coneTor l p).obj M).obj ⟨c.content.erase x⟩) at h1
  omega

/-- **One more vertex**, the dimension in degree zero. -/
theorem letterDim_coneTor_cons_zero : letterDim ((coneTor (v :: l) 0).obj M) c =
    finrank F (((coneTor l 0).obj M).obj c ⧸
      LinearMap.range (vertexLinear v ((coneTor l 0).obj M) c)) := by
  have h1 : letterDim ((coneTor (v :: l) 0).obj M) c + vertexRank v ((coneTor l 0).obj M) c =
      finrank F (((coneTor l 0).obj M).obj c) := finrank_homology_vertexCone_zero v
    ((iteratedCone l).obj ((ChainComplex.single₀ _).obj M)) c
  have h2 := Submodule.finrank_quotient_add_finrank
    (LinearMap.range (vertexLinear v ((coneTor l 0).obj M) c))
  rw [vertexRank] at h1
  omega

end Cons

/-! ### Right exactness and direct sums -/

/-- **`Tor_0` is right exact**: it preserves epimorphisms. Exactness in the middle is
`TopComb.GraphAsymptotics.coneTor_exact₂`. -/
instance epi_coneTor_zero_map {M N : LetterModule X I F} (f : M ⟶ N) [Epi f] :
    Epi ((coneTor l 0).map f) := by
  induction l with
  | nil =>
    have h := singleObjHomologySelfIso_hom_naturality (ComplexShape.down ℕ) 0 f
    have : Epi (homologyMap ((ChainComplex.single₀ _).map f) 0 ≫
      (singleObjHomologySelfIso (.down ℕ) 0 N).hom) := h ▸ epi_comp _ _
    exact (epi_comp_iff_of_isIso _ (singleObjHomologySelfIso (.down ℕ) 0 N).hom).1 this
  | cons v l ih =>
    have h := natConeι_naturality (vertexMap v)
      ((iteratedCone l).map ((ChainComplex.single₀ _).map f)) 0
    have h1 : Epi ((killEnds v.ends).map ((coneTor l 0).map f)) := inferInstance
    have h2 : Epi (coneTorι l v M 0 ≫ (coneTor (v :: l) 0).map f) := by
      refine Eq.mpr (congrArg Epi h) (@epi_comp _ _ _ _ _ _ h1 _ (epi_coneTorι_zero l v N))
    exact epi_of_epi (coneTorι l v M 0) _

attribute [local instance] Abelian.hasFiniteBiproducts

theorem letterDim_biproduct {J : Type} [Fintype J] (M : J → LetterModule X I F)
    [∀ j c, FiniteDimensional F ((M j).obj c)] (c : LetterContent X I) :
    letterDim (⨁ M) c = ∑ j, letterDim (M j) c :=
  ((((evaluation _ _).obj c).mapBiproduct M ≪≫
    ModuleCat.biproductIsoPi fun j => (M j).obj c).toLinearEquiv.finrank_eq).trans
      (finrank_pi_fintype F)

/-- **Direct sums** of finitely many letter modules. -/
theorem letterDim_coneTor_biproduct {J : Type} [Fintype J] (M : J → LetterModule X I F)
    [∀ j c, FiniteDimensional F ((M j).obj c)] (c : LetterContent X I) :
    letterDim ((coneTor l p).obj (⨁ M)) c = ∑ j, letterDim ((coneTor l p).obj (M j)) c :=
  (letterDim_congr ((coneTor l p).mapBiproduct M) c).trans
    (letterDim_biproduct (fun j => (coneTor l p).obj (M j)) c)

end TopComb.GraphAsymptotics
