module

public import TopComb.BigradedReduction.Presentation
public import Mathlib.Algebra.Field.ZMod

/-!
# Homology of bifiltered chain complexes

In the coefficient model of §2 of arXiv:2512.08652, structure maps are inclusions.
A common ambient space allows the same differential to act in every bidegree. The
homology objects are bipersistence modules, with the structure maps induced on quotients.
A lifting criterion proves that the augmentation induces an isomorphism of these functors.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace TopComb.PathResolution

open BigradedReduction PersistenceModules

/-- Coefficients in §2 of arXiv:2512.08652. -/
abbrev K := ZMod 2

variable {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Bifiltered chains in ambient coordinates. The integer index permits extension by
zero below degree zero, so the same formulas cover the bottom of a complex. -/
structure Chains (V : Type) [AddCommGroup V] [Module K V] where
  /-- Chains of one homological degree available at the indicated bidegree. -/
  space : ℤ → Grade → Submodule K V
  mono (i : ℤ) : Monotone (space i)
  /-- Boundary on the common ambient space. -/
  d : V →ₗ[K] V
  lowers {i : ℤ} {s : Grade} {x : V} : x ∈ space i s → d x ∈ space (i - 1) s
  square (x : V) : d (d x) = 0

namespace Chains

variable (C : Chains V)

/-- Chain groups with inclusions as structure maps. -/
def group (i : ℤ) : Persistence K where
  obj s := ModuleCat.of K (C.space i s)
  map f := ModuleCat.ofHom (Submodule.inclusion (C.mono i (leOfHom f)))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Differential as a morphism of bipersistence modules. -/
def boundary (i : ℤ) : C.group i ⟶ C.group (i - 1) :=
  homMk _ _ (fun s ↦ (C.d.domRestrict (C.space i s)).codRestrict (C.space (i - 1) s)
    fun x ↦ C.lowers x.2) fun _ _ ↦ rfl

/-- The cycles available by grade `s`. -/
def cycles (i : ℤ) (s : Grade) : Submodule K V := C.space i s ⊓ LinearMap.ker C.d

/-- Boundaries as a submodule of the cycles. -/
def boundaries (i : ℤ) (s : Grade) : Submodule K (C.cycles i s) :=
  ((C.space (i + 1) s).map C.d).comap (C.cycles i s).subtype

theorem mem_boundaries {i : ℤ} {s : Grade} (x : C.cycles i s) :
    x ∈ C.boundaries i s ↔ ∃ y ∈ C.space (i + 1) s, C.d y = x.val := Iff.rfl

theorem boundary_mem_cycles {i : ℤ} {s : Grade} {x : V} (hx : x ∈ C.space (i + 1) s) :
    C.d x ∈ C.cycles i s :=
  ⟨by simpa using C.lowers hx, C.square x⟩

/-- Inclusion on cycle representatives, descended to the quotients by boundaries. -/
def transition (i : ℤ) {s t : Grade} (h : s ≤ t) :
    (C.cycles i s ⧸ C.boundaries i s) →ₗ[K] (C.cycles i t ⧸ C.boundaries i t) :=
  (C.boundaries i s).mapQ (C.boundaries i t)
    (Submodule.inclusion (cycles_mono h)) (by
      intro x hx
      obtain ⟨y, hy, he⟩ := (C.mem_boundaries x).mp hx
      exact ⟨y, C.mono (i + 1) h hy, he⟩)
where
  cycles_mono {s t : Grade} (h : s ≤ t) : C.cycles i s ≤ C.cycles i t :=
    inf_le_inf (C.mono i h) le_rfl

/-- Persistent homology in degree `i`. -/
def homology (i : ℤ) : Persistence K where
  obj s := ModuleCat.of K (C.cycles i s ⧸ C.boundaries i s)
  map f := ModuleCat.ofHom (C.transition i (leOfHom f))
  map_id _ := by
    ext x
    rfl
  map_comp _ _ := by
    ext x
    rfl

end Chains

/-- A chain map in ambient coordinates preserving both indices. -/
structure ChainMap (F : Chains V) (C : Chains W) where
  /-- Linear map on the ambient spaces. -/
  map : V →ₗ[K] W
  respects {i : ℤ} {s : Grade} {x : V} : x ∈ F.space i s → map x ∈ C.space i s
  commutes (x : V) : map (F.d x) = C.d (map x)

namespace ChainMap

variable {F : Chains V} {C : Chains W} (π : ChainMap F C)

/-- The chain map restricted to a single homological degree. -/
def component (i : ℤ) : F.group i ⟶ C.group i :=
  homMk _ _ (fun s ↦ (π.map.domRestrict (F.space i s)).codRestrict (C.space i s)
    fun x ↦ π.respects x.2) fun _ _ ↦ rfl

theorem component_boundary (i : ℤ) :
    π.component i ≫ C.boundary i = F.boundary i ≫ π.component (i - 1) := by
  ext s x
  exact Subtype.ext (π.commutes x.val).symm

/-- The restriction to cycles. -/
def onCycles (i : ℤ) (s : Grade) : F.cycles i s →ₗ[K] C.cycles i s :=
  (π.map.domRestrict (F.cycles i s)).codRestrict _ fun x ↦
    ⟨π.respects x.2.1, show C.d (π.map x.val) = 0 by
      rw [← π.commutes, LinearMap.mem_ker.mp x.2.2, map_zero]⟩

/-- Induced map on homology at a fixed grade. -/
def induced (i : ℤ) (s : Grade) :
    (F.cycles i s ⧸ F.boundaries i s) →ₗ[K] (C.cycles i s ⧸ C.boundaries i s) :=
  (F.boundaries i s).mapQ (C.boundaries i s) (π.onCycles i s) (by
    intro x hx
    obtain ⟨y, hy, he⟩ := (F.mem_boundaries x).mp hx
    exact ⟨π.map y, π.respects hy, (π.commutes y).symm.trans (congrArg π.map he)⟩)

/-- The family of induced maps as a morphism of bipersistence modules. -/
def onHomology (i : ℤ) : F.homology i ⟶ C.homology i where
  app s := ModuleCat.ofHom (π.induced i s)
  naturality {s t} f := by
    ext x
    obtain ⟨z, rfl⟩ := (F.boundaries i s).mkQ_surjective x
    rfl

/-- The simultaneous lift in equations (19)–(20) of arXiv:2512.08652. -/
def LiftsCycles : Prop :=
  ∀ (i : ℤ) (s : Grade) (x : W) (y : V), x ∈ C.space (i + 1) s → y ∈ F.space i s →
    C.d x = π.map y → F.d y = 0 →
      ∃ a ∈ F.space (i + 1) s, π.map a = x ∧ F.d a = y

theorem induced_bijective (lift : π.LiftsCycles) (i : ℤ) (s : Grade) :
    Function.Bijective (π.induced i s) := by
  constructor
  · apply (LinearMap.ker_eq_bot).mp
    apply eq_bot_iff.mpr
    intro v hv
    obtain ⟨y, rfl⟩ := (F.boundaries i s).mkQ_surjective v
    have hy : π.onCycles i s y ∈ C.boundaries i s :=
      (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hv)
    obtain ⟨x, hx, he⟩ := (C.mem_boundaries _).mp hy
    obtain ⟨a, ha, _, hd⟩ := lift i s x y.val hx y.2.1 he y.2.2
    exact (Submodule.mem_bot K).mpr ((Submodule.Quotient.mk_eq_zero _).mpr ⟨a, ha, hd⟩)
  · intro v
    obtain ⟨x, rfl⟩ := (C.boundaries i s).mkQ_surjective v
    have hx : x.val ∈ C.space (i - 1 + 1) s := by simpa using x.2.1
    obtain ⟨a, ha, he, hd⟩ := lift (i - 1) s x.val 0 hx (Submodule.zero_mem _)
      ((LinearMap.mem_ker.mp x.2.2).trans (map_zero π.map).symm) (map_zero _)
    let y : F.cycles i s := ⟨a, by simpa using ha, hd⟩
    exact ⟨(F.boundaries i s).mkQ y,
      congrArg (C.boundaries i s).mkQ (show π.onCycles i s y = x from Subtype.ext he)⟩

/-- The lifting calculation of Appendix A.1 of arXiv:2512.08652 implies a
quasi-isomorphism, by lifting cycles and testing boundaries on representatives. -/
theorem isIso_onHomology (lift : π.LiftsCycles) (i : ℤ) : IsIso (π.onHomology i) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro s
  let e := LinearEquiv.ofBijective (π.induced i s) (π.induced_bijective lift i s)
  exact e.toModuleIso.isIso_hom

/-- A free resolution in the sense of §2 of arXiv:2512.08652. Every summand of each
chain group of the domain is supported on a principal upset. -/
structure IsFreeResolution : Prop where
  free (i : ℤ) : ∃ (A : Type) (birth : A → Grade),
    Nonempty (IntervalDecomposition (F.group i) fun a ↦ Set.Ici (birth a))
  quasiIso (i : ℤ) : IsIso (π.onHomology i)

end ChainMap

end TopComb.PathResolution
