module

public import TopComb.AlgebraicHelly.ShatterSpectralRanks

/-! # The natural filtration at a spectral-sequence position

At a fixed position with zero outgoing differential on all pages, the
canonical successive quotient maps define an increasing filtration of
the initial page. The rank on consecutive associated graded pieces is
bounded by the rank of the map on the corresponding incoming
page entry.
-/

@[expose] public section
noncomputable section
open CategoryTheory Module

universe u v

namespace TopComb.AlgebraicHelly

variable {F : Type u} [Field F] {ι : Type*} {c : ℤ → ComplexShape ι} {r₀ : ℤ}

/-- Recursive page index; the successor equation is definitional. -/
def shatterPageNumber (r₀ : ℤ) : ℕ → ℤ
  | 0 => r₀
  | n+1 => shatterPageNumber r₀ n + 1

@[simp] theorem shatterPageNumber_eq (r₀ : ℤ) (n : ℕ) :
    shatterPageNumber r₀ n = r₀+n := by
  induction n with
  | zero => simp [shatterPageNumber]
  | succ n ih => simp [shatterPageNumber,ih,add_assoc]

theorem shatterPageNumber_ge (r₀ : ℤ) (n : ℕ) : r₀ ≤ shatterPageNumber r₀ n := by
  simp

variable (E : SpectralSequence (ModuleCat.{v} F) c r₀) (i : ι)

/-- All outgoing differentials at the distinguished position vanish. -/
abbrev ShatterNoOutgoing : Prop := ∀ r (hr : r₀ ≤ r), (E.page r hr).d i ((c r).next i) = 0

variable (hz : ShatterNoOutgoing E i)

/-- Composite quotient from the initial page to page number r₀+n,
at the distinguished position. -/
def shatterBottomMap : (n : ℕ) → (E.page r₀ le_rfl).X i →ₗ[F]
    (E.page (shatterPageNumber r₀ n) (shatterPageNumber_ge _ _)).X i
  | 0 => LinearMap.id
  | n+1 => (shatterPageQuotient E _ (shatterPageNumber_ge _ _) i
      (hz _ _)).comp (shatterBottomMap n)

theorem shatterBottomMap_surjective (n : ℕ) :
    Function.Surjective (shatterBottomMap E i hz n) := by
  induction n with
  | zero => exact Function.surjective_id
  | succ n ih =>
    exact (shatterPageQuotient_surjective E _ _ i (hz _ _)).comp ih

/-- Kernel of the composite quotient: the classes lost by the given page. -/
def shatterFiltration (n : ℕ) : Submodule F ((E.page r₀ le_rfl).X i) :=
  LinearMap.ker (shatterBottomMap E i hz n)

@[simp] theorem shatterFiltration_zero : shatterFiltration E i hz 0 = ⊥ :=
  LinearMap.ker_id

theorem shatterFiltration_succ_mono (n : ℕ) :
    shatterFiltration E i hz n ≤ shatterFiltration E i hz (n+1) := by
  intro x hx
  change shatterBottomMap E i hz n x = 0 at hx
  change shatterPageQuotient E _ _ i (hz _ _) (shatterBottomMap E i hz n x) = 0
  rw [hx,map_zero]

/-- At page r₀+n, the image of the next filtration piece is precisely the
incoming differential image. -/
theorem shatterFiltration_map_succ (n : ℕ) :
    (shatterFiltration E i hz (n+1)).map (shatterBottomMap E i hz n) =
      LinearMap.range ((E.page (shatterPageNumber r₀ n) (shatterPageNumber_ge _ _)).d
        ((c (shatterPageNumber r₀ n)).prev i) i).hom := by
  rw [← shatter_ker_pageQuotient E _ _ i (hz _ _)]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · intro hx
    obtain ⟨y,rfl⟩ := shatterBottomMap_surjective E i hz n x
    exact ⟨y,hx,rfl⟩

variable {E} {i} {hz} {E' : SpectralSequence (ModuleCat.{v} F) c r₀}
    {hz' : ShatterNoOutgoing E' i}

/-- Naturality of the composite bottom-page quotient. -/
theorem shatterBottomMap_natural (φ : E ⟶ E') (n : ℕ) :
    (shatterBottomMap E' i hz' n).comp ((φ.hom r₀ le_rfl).f i).hom =
      ((φ.hom (shatterPageNumber r₀ n) (shatterPageNumber_ge _ _)).f i).hom.comp
        (shatterBottomMap E i hz n) := by
  induction n with
  | zero => ext x; rfl
  | succ n ih =>
    ext x
    change shatterPageQuotient E' _ _ i (hz' _ _) (shatterBottomMap E' i hz' n
      (((φ.hom r₀ le_rfl).f i).hom x)) =
      ((φ.hom (shatterPageNumber r₀ n+1) (by have h := shatterPageNumber_ge r₀ n; omega)).f i).hom
        (shatterPageQuotient E _ _ i (hz _ _) (shatterBottomMap E i hz n x))
    have hh := LinearMap.congr_fun ih x
    simp only [LinearMap.comp_apply] at hh
    rw [hh]
    have hn := LinearMap.congr_fun (shatterPageQuotient_natural φ
      (shatterPageNumber r₀ n) (shatterPageNumber_ge _ _) i (hz _ _) (hz' _ _))
      (shatterBottomMap E i hz n x)
    exact hn

/-- The kernels of natural page quotients are natural. -/
theorem shatterFiltration_natural (φ : E ⟶ E') (n : ℕ)
    {x : (E.page r₀ le_rfl).X i} (hx : x ∈ shatterFiltration E i hz n) :
    ((φ.hom r₀ le_rfl).f i).hom x ∈ shatterFiltration E' i hz' n := by
  change shatterBottomMap E i hz n x = 0 at hx
  change shatterBottomMap E' i hz' n (((φ.hom r₀ le_rfl).f i).hom x) = 0
  have hh := LinearMap.congr_fun (shatterBottomMap_natural (hz := hz) (hz' := hz') φ n) x
  simp only [LinearMap.comp_apply] at hh
  rw [hh,hx,map_zero]

variable (E i hz)

/-- Associated graded of the filtration. -/
abbrev ShatterGrade (n : ℕ) :=
  shatterFiltration E i hz (n+1) ⧸
    (shatterFiltration E i hz n).submoduleOf (shatterFiltration E i hz (n+1))

/-- The graded piece injects canonically into the corresponding page. -/
def shatterGradeEmbedding (n : ℕ) :
    ShatterGrade E i hz n →ₗ[F]
      (E.page (shatterPageNumber r₀ n) (shatterPageNumber_ge _ _)).X i :=
  Submodule.liftQ _ ((shatterBottomMap E i hz n).comp (shatterFiltration E i hz (n+1)).subtype)
    (by intro x hx; exact hx)

theorem shatterGradeEmbedding_injective (n : ℕ) :
    Function.Injective (shatterGradeEmbedding E i hz n) := by
  intro x y hxy
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  apply (Submodule.Quotient.eq _).mpr
  change (a-b).1 ∈ shatterFiltration E i hz n
  change shatterBottomMap E i hz n (a.1-b.1) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr hxy

theorem shatterGradeEmbedding_range (n : ℕ) :
    LinearMap.range (shatterGradeEmbedding E i hz n) =
      LinearMap.range ((E.page (shatterPageNumber r₀ n) (shatterPageNumber_ge _ _)).d
        ((c (shatterPageNumber r₀ n)).prev i) i).hom := by
  rw [← shatterFiltration_map_succ E i hz n]
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨z.1,z.2,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨Submodule.Quotient.mk ⟨y,hy⟩,rfl⟩

variable {E i hz}

/-- The induced map on consecutive filtration quotients. -/
def shatterGradeMap (φ : E ⟶ E') (n : ℕ) :
    ShatterGrade E i hz n →ₗ[F] ShatterGrade E' i hz' n :=
  Submodule.mapQ _ _ (((φ.hom r₀ le_rfl).f i).hom.restrict
    (fun _x hx => shatterFiltration_natural (hz := hz) (hz' := hz') φ (n+1) hx))
    (fun _x hx => shatterFiltration_natural (hz := hz) (hz' := hz') φ n hx)

/-- The grade embeddings intertwine the grade map and the page map. -/
theorem shatterGradeMap_comm (φ : E ⟶ E') (n : ℕ) :
    (shatterGradeEmbedding E' i hz' n).comp (shatterGradeMap (hz := hz) (hz' := hz') φ n) =
      ((φ.hom (shatterPageNumber r₀ n) (shatterPageNumber_ge _ _)).f i).hom.comp
        (shatterGradeEmbedding E i hz n) := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact LinearMap.congr_fun (shatterBottomMap_natural (hz := hz) (hz' := hz') φ n) y.1

/-- The grade rank is controlled by the incoming page map, not by
dimensions of the entire target page. -/
theorem shatterGradeMap_rank_le (φ : E ⟶ E') (n : ℕ)
    [Module.Finite F ((E.page r₀ le_rfl).X i)]
    [Module.Finite F ((E.page (shatterPageNumber r₀ n) (shatterPageNumber_ge _ _)).X
      ((c (shatterPageNumber r₀ n)).prev i))] :
    finrank F (LinearMap.range (shatterGradeMap (hz := hz) (hz' := hz') φ n)) ≤
      finrank F (LinearMap.range ((φ.hom (shatterPageNumber r₀ n)
        (shatterPageNumber_ge _ _)).f ((c (shatterPageNumber r₀ n)).prev i)).hom) := by
  rw [← shatter_rank_comp_injective _ _ (shatterGradeEmbedding_injective E' i hz' n),
    shatterGradeMap_comm]
  rw [LinearMap.range_comp,shatterGradeEmbedding_range,← LinearMap.range_comp]
  exact shatter_rank_incoming_image_le φ _ _ _

end TopComb.AlgebraicHelly
