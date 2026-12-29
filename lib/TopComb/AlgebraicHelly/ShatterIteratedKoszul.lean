module

public import TopComb.AlgebraicHelly.ShatterKoszulGradedAction
public import TopComb.AlgebraicHelly.ShatterKoszulFiniteWeight
public import TopComb.AlgebraicHelly.ShatterSupportHomology

/-! # Koszul totals of graded cochain families

The partial Koszul total is a graded family of cochain complexes with
commuting degree-one multiplication maps. A second Koszul construction
can therefore be performed on those cochain complexes.
-/

@[expose] public section
noncomputable section
open CategoryTheory Module HomologicalComplex Finset
open TopComb.Leray.ShatterKoszul

universe u v w z

namespace TopComb.AlgebraicHelly

variable {F : Type u} [Field F]

/-- A graded family of cochain complexes with commuting degree-one
operators indexed by the second list of forms. -/
structure ShatterGradedCochains (F : Type u) [Field F] (J : Type z) where
  /-- The cochain complex in polynomial degree `k`. -/
  P : ℕ → CochainComplex (ModuleCat.{v} F) ℤ
  /-- Multiplication by the form `i`, from polynomial degree `k` to `k + 1`. -/
  mul : ∀ (_i : J) (k : ℕ), P k ⟶ P (k+1)
  commute : ∀ (i j : J) (k : ℕ), mul i k ≫ mul j (k+1) = mul j k ≫ mul i (k+1)

namespace ShatterGradedCochains

variable {J : Type v} [Fintype J] [DecidableEq J] (C : ShatterGradedCochains.{u,v,v} F J)

/-- The array of all polynomial grades and exterior slots. -/
abbrev Array (q : ℤ) := ∀ _e k : ℕ, Finset J → (C.P k).X q

/-- The fixed internal degree and exterior column subspace. -/
def Group (N : ℕ) (p q : ℤ) : Submodule F (C.Array q) where
  carrier := {x | ∀ (e k : ℕ) (I : Finset J), ¬(p=-(e:ℤ) ∧ e+k=N ∧ I.card=e) → x e k I=0}
  zero_mem' := fun _ _ _ _ => rfl
  add_mem' := by intro x y hx hy e k I h; exact congrArg₂ (·+·) (hx e k I h) (hy e k I h) |>.trans (zero_add _)
  smul_mem' := by intro a x hx e k I h; change a • x e k I=0; rw [hx e k I h,smul_zero]

/-- Vertical cochain differential on the coefficients. -/
def V (q : ℤ) : C.Array (q-1) →ₗ[F] C.Array q where
  toFun x e k I := (C.P k).d (q-1) q (x e k I)
  map_add' x y := by funext e k I; exact map_add _ _ _
  map_smul' a x := by funext e k I; exact map_smul ((C.P k).d (q-1) q).hom a _

omit [Fintype J] [DecidableEq J] in
@[simp] theorem V_apply (q : ℤ) (x : C.Array (q-1)) (e k : ℕ) (I : Finset J) :
    C.V q x e k I = (C.P k).d (q-1) q (x e k I) := rfl

/-- Horizontal differential, given by the degree-one maps and
exterior deletions. -/
def H (q : ℤ) : C.Array q →ₗ[F] C.Array q where
  toFun x e k I := match k with
    | 0 => 0
    | k+1 => ∑ i ∈ univ \ I, (C.mul i k).f q (x (e+1) k (insert i I))
  map_add' x y := by
    funext e k I
    cases k with
    | zero => exact (zero_add 0).symm
    | succ k => simp only [Pi.add_apply,map_add,sum_add_distrib]
  map_smul' a x := by
    funext e k I
    cases k with
    | zero => exact (smul_zero a).symm
    | succ k => simp only [Pi.smul_apply,map_smul,smul_sum,RingHom.id_apply]

@[simp] theorem H_zero (q : ℤ) (x : C.Array q) (e : ℕ) (I : Finset J) : C.H q x e 0 I=0 := rfl
@[simp] theorem H_succ (q : ℤ) (x : C.Array q) (e k : ℕ) (I : Finset J) :
    C.H q x e (k+1) I = ∑ i ∈ univ \ I, (C.mul i k).f q (x (e+1) k (insert i I)) := rfl

omit [Fintype J] [DecidableEq J] in
theorem V_sq (q : ℤ) (x : C.Array (q-1-1)) : C.V q (C.V (q-1) x)=0 := by
  funext e k I
  simp only [V_apply,Pi.zero_apply]
  rw [← ModuleCat.comp_apply,HomologicalComplex.d_comp_d]
  rfl

theorem H_sq [CharP F 2] (q : ℤ) (x : C.Array q) : C.H q (C.H q x)=0 := by
  funext e k I
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [H_succ,map_sum,Pi.zero_apply]
      have he (i : J) : univ \ insert i I=(univ \ I).erase i := by ext j; simp
      simp_rw [he]
      rw [Finset.sum_sigma']
      refine Finset.sum_involution (fun z _ => ⟨z.2,z.1⟩) ?_ ?_ ?_ ?_
      · rintro ⟨i,j⟩ hij
        dsimp only
        have hc := congrArg (fun f : C.P k ⟶ C.P (k+1+1) => f.f q) (C.commute j i k)
        have hh := ConcreteCategory.congr_hom hc (x (e+1+1) k (insert j (insert i I)))
        change (C.mul i (k+1)).f q ((C.mul j k).f q _) =
          (C.mul j (k+1)).f q ((C.mul i k).f q _) at hh
        rw [insert_comm i j,hh,← two_smul F,show (2:F)=0 by exact CharP.cast_eq_zero F 2,zero_smul]
      · rintro ⟨i,j⟩ hij _
        exact fun h => (mem_erase.mp (mem_sigma.mp hij).2).1 (congrArg Sigma.fst h)
      · rintro ⟨i,j⟩ hij
        obtain ⟨hi,hj⟩ := mem_sigma.mp hij
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        exact mem_sigma.mpr ⟨hj,mem_erase.mpr ⟨hne.symm,hi⟩⟩
      · rintro ⟨i,j⟩ hij
        rfl

theorem VH_commute (q : ℤ) (x : C.Array (q-1)) : C.V q (C.H (q-1) x)=C.H q (C.V q x) := by
  funext e k I
  cases k with
  | zero => simp
  | succ k =>
    simp only [V_apply,H_succ,map_sum]
    apply sum_congr rfl
    intro i hi
    exact Hom.comm_apply (C.mul i k) (q-1) q _

omit [Fintype J] [DecidableEq J] in
theorem V_group (N : ℕ) (p q : ℤ) {x : C.Array (q-1)} (hx : x∈C.Group N p (q-1)) :
    C.V q x∈C.Group N p q := by
  intro e k I h
  rw [V_apply,hx e k I h,map_zero]

theorem H_group (N : ℕ) (p q : ℤ) {x : C.Array q} (hx : x∈C.Group N (p-1) q) :
    C.H q x∈C.Group N p q := by
  intro e k I h
  cases k with
  | zero => rfl
  | succ k =>
    rw [H_succ]
    apply sum_eq_zero
    intro i hi
    rw [hx _ _ _ (by
      intro hh
      apply h
      obtain ⟨h₁,h₂,h₃⟩ := hh
      rw [card_insert_of_notMem (mem_sdiff.mp hi).2] at h₃
      exact ⟨by omega,by omega,by omega⟩),map_zero]

/-- The second Koszul bicomplex in one fixed total internal degree. -/
def bicomplex [CharP F 2] (N : ℕ) : ShatterDoubleComplex F where
  V p q := ModuleCat.of F (C.Group N p q)
  vertical p q := (C.V q).restrict fun _ hx => C.V_group N p q hx
  horizontal p q := (C.H q).restrict fun _ hx => C.H_group N p q hx
  vertical_sq p q := by apply LinearMap.ext; intro x; apply Subtype.ext; exact C.V_sq q x.1
  horizontal_sq p q := by apply LinearMap.ext; intro x; apply Subtype.ext; exact C.H_sq q x.1
  commute p q := by apply LinearMap.ext; intro x; apply Subtype.ext; exact C.VH_commute q x.1

/-- Outside the exterior-column range, the coefficient group vanishes. -/
theorem zero_columns [CharP F 2] (N : ℕ) (p q : ℤ) (hp : p < -(Fintype.card J:ℤ) ∨ 0 < p) :
    Subsingleton ((C.bicomplex N).V p q) := by
  refine ⟨fun x y => Subtype.ext ?_⟩
  funext e k I
  have h : ¬(p=-(e:ℤ) ∧ e+k=N ∧ I.card=e) := by
    intro ⟨h₁,_,h₃⟩
    have hc := I.card_le_univ
    rcases hp with hp | hp <;> omega
  exact (x.2 e k I h).trans (y.2 e k I h).symm

theorem finite_filtration [CharP F 2] (N : ℕ) :
    (C.bicomplex N).filtration.IsFiniteBetween (-(Fintype.card J:ℤ)) 0 :=
  (C.bicomplex N).filtration_finite _ _ (C.zero_columns N)

/-- All coefficient coordinates of the specified exterior column. -/
abbrev ColumnIndex (J : Type z) (N : ℕ) (p : ℤ) :=
  {a : ℕ × ℕ × Finset J // p=-(a.1:ℤ) ∧ a.1+a.2.1=N ∧ a.2.2.card=a.1}

/-- Evaluation of a group on its supported coordinates. -/
def groupEval (N : ℕ) (p q : ℤ) (a : ColumnIndex J N p) :
    C.Group N p q →ₗ[F] (C.P a.1.2.1).X q where
  toFun x := x.1 a.1.1 a.1.2.1 a.1.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype J] [DecidableEq J] in
/-- Joint evaluation is a bijection because all other coordinates vanish. -/
theorem groupEval_bijective (N : ℕ) (p q : ℤ) :
    Function.Bijective (fun x : C.Group N p q => fun a : ColumnIndex J N p => C.groupEval N p q a x) := by
  constructor
  · intro x y h
    apply Subtype.ext
    funext e k I
    by_cases hh : p=-(e:ℤ) ∧ e+k=N ∧ I.card=e
    · exact congrFun h ⟨(e,k,I),hh⟩
    · exact (x.2 _ _ _ hh).trans (y.2 _ _ _ hh).symm
  · intro y
    let x : C.Array q := fun e k I => if h : p=-(e:ℤ) ∧ e+k=N ∧ I.card=e then y ⟨(e,k,I),h⟩ else 0
    have hx : x∈C.Group N p q := by
      intro e k I h
      change (if h' : p=-(e:ℤ) ∧ e+k=N ∧ I.card=e then y ⟨(e,k,I),h'⟩ else (0 : (C.P k).X q))=0
      rw [dite_eq_right h]
    refine ⟨⟨x,hx⟩,?_⟩
    funext a
    change x a.1.1 a.1.2.1 a.1.2.2 = y a
    simp [x,a.2]

/-- Evaluation of a vertical column at a coefficient coordinate. -/
def columnTermEval [CharP F 2] (N : ℕ) (p q : ℤ) (a : ColumnIndex J N p) :
    ((C.bicomplex N).verticalColumn p).X q →ₗ[F] (C.P a.1.2.1).X q :=
  (C.groupEval N p q a).comp ((C.bicomplex N).columnEvalEquivAt p q (q+p) (by omega)).toLinearMap

theorem columnTermEval_bijective [CharP F 2] (N : ℕ) (p q : ℤ) :
    Function.Bijective (fun x : ((C.bicomplex N).verticalColumn p).X q =>
      fun a : ColumnIndex J N p => C.columnTermEval N p q a x) :=
  (C.groupEval_bijective N p q).comp ((C.bicomplex N).columnEvalEquivAt p q (q+p) (by omega)).bijective

/-- The evaluation of a vertical column is a cochain map. -/
def columnEval [CharP F 2] (N : ℕ) (p : ℤ) (a : ColumnIndex J N p) :
    (C.bicomplex N).verticalColumn p ⟶ C.P a.1.2.1 where
  f q := ModuleCat.ofHom (C.columnTermEval N p q a)
  comm' n m hn := by
    have he : n=m-1 := by change n+1=m at hn; omega
    subst n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let B := C.bicomplex N
    have h := B.columnEvalEquivAt_d p m ((m-1)+p) (m+p) (by omega) (by omega) x
    exact (congrArg (C.groupEval N p m a) h).symm

/-- The first page of the complementary Koszul bicomplex is a
product of the cohomology spaces of the partial Koszul totals. -/
def firstPageEquiv [CharP F 2] (N : ℕ) (p q : ℤ) :
    ((C.bicomplex N).filtration.spectralSequence.page 1).X (p,q) ≃ₗ[F]
      (∀ a : ColumnIndex J N p, (C.P a.1.2.1).homology q) :=
  ((C.bicomplex N).firstPageVerticalEquiv p q).trans
    (shatterHomologyProductEquiv (C.columnEval N p) (C.columnTermEval_bijective N p) q)

/-- Larger-weight complementary first-page entries vanish at a maximum
of the partial cohomology weight. -/
theorem firstPage_zero_high_weight [CharP F 2] (N : ℕ) (w p q : ℤ)
    (h : ∀ (k : ℕ) (q' : ℤ), w < (k:ℤ)+q' → Subsingleton ((C.P k).homology q'))
    (hpq : w < (N:ℤ)+p+q) :
    Subsingleton (((C.bicomplex N).filtration.spectralSequence.page 1).X (p,q)) := by
  let : ∀ a : ColumnIndex J N p, Subsingleton ((C.P a.1.2.1).homology q) := fun a =>
    h _ _ (by obtain ⟨h₁,h₂,_⟩ := a.2; omega)
  exact (C.firstPageEquiv N p q).injective.subsingleton

/-- A nontrivial partial cohomology group gives a nontrivial first
page at the top complementary exterior column. -/
theorem firstPage_nontrivial_top [CharP F 2] (j : ℕ) (q : ℤ)
    (h : Nontrivial ((C.P j).homology q)) :
    Nontrivial (((C.bicomplex (j+Fintype.card J)).filtration.spectralSequence.page 1).X
      (-(Fintype.card J:ℤ),q)) := by
  let a : ColumnIndex J (j+Fintype.card J) (-(Fintype.card J:ℤ)) :=
    ⟨(Fintype.card J,j,univ),⟨rfl,by change Fintype.card J+j=j+Fintype.card J; omega,card_univ⟩⟩
  let : Nontrivial ((C.P a.1.2.1).homology q) := h
  let : Nontrivial (∀ a : ColumnIndex J (j+Fintype.card J) (-(Fintype.card J:ℤ)),
      (C.P a.1.2.1).homology q) := (Function.surjective_eval a).nontrivial
  exact (C.firstPageEquiv _ _ q).symm.injective.nontrivial

/-- A maximum-weight nonzero class in the partial Koszul cohomology
survives from the complementary first page into total
cohomology. In particular no independent top-E₂ or outgoing-vanishing
premise is needed. -/
theorem maximal_weight_survives [CharP F 2] (j : ℕ) (q : ℤ)
    (h : Nontrivial ((C.P j).homology q))
    (hmax : ∀ (k : ℕ) (q' : ℤ), (j:ℤ)+q < (k:ℤ)+q' → Subsingleton ((C.P k).homology q')) :
    Nontrivial ((C.bicomplex (j+Fintype.card J)).total.homology (-(Fintype.card J:ℤ)+q)) := by
  let m := Fintype.card J
  let B := C.bicomplex (j+m)
  let E : CohomologicalSpectralSequence (ModuleCat.{v} F) 1 :=
    { page := fun r hr => B.filtration.spectralSequence.page r (by omega)
      iso := fun r r' i hrr hr => B.filtration.spectralSequence.iso r r' i hrr (by omega) }
  let : Nontrivial ((E.page 1).X (-(m:ℤ),q)) := C.firstPage_nontrivial_top j q h
  have hsrc : ∀ r : ℤ, 1 ≤ r → Subsingleton ((E.page 1).X ((ComplexShape.up' (⟨r,1-r⟩ : ℤ×ℤ)).prev (-(m:ℤ),q))) := by
    intro r hr
    have hp : (ComplexShape.up' (⟨r,1-r⟩ : ℤ×ℤ)).prev (-(m:ℤ),q)=(-(m:ℤ)-r,q+r-1) := by
      apply ComplexShape.prev_eq'
      change (-(m:ℤ)-r,q+r-1)+(r,1-r)=(-(m:ℤ),q)
      exact Prod.ext (by change -(m:ℤ)-r+r=-(m:ℤ); omega) (by change q+r-1+(1-r)=q; omega)
    rw [hp]
    exact (C.finite_filtration (j+m)).subsingleton_page 1 (by decide) (Or.inl (by omega)) _
  have htgt : ∀ r : ℤ, 1 ≤ r → Subsingleton ((E.page 1).X ((ComplexShape.up' (⟨r,1-r⟩ : ℤ×ℤ)).next (-(m:ℤ),q))) := by
    intro r hr
    have hp : (ComplexShape.up' (⟨r,1-r⟩ : ℤ×ℤ)).next (-(m:ℤ),q)=(-(m:ℤ)+r,q-r+1) := by
      apply ComplexShape.next_eq'
      change (-(m:ℤ),q)+(r,1-r)=(-(m:ℤ)+r,q-r+1)
      exact Prod.ext rfl (by change q+(1-r)=q-r+1; omega)
    rw [hp]
    exact C.firstPage_zero_high_weight (j+m) ((j:ℤ)+q) _ _ hmax (by push_cast; omega)
  have hentry : Nontrivial ((B.filtration.spectralSequence.page 2).X (-(m:ℤ),q)) :=
    shatter_spectral_survivor E _ hsrc htgt 1
  apply shatter_top_survivor_total B.filtration (C.finite_filtration (j+m)) m q (j+m:ℕ) _ _ hentry
  · intro p q' hp
    exact (C.finite_filtration (j+m)).subsingleton_page 2 (by decide) (Or.inl hp) _
  · intro p q' hp
    let : Subsingleton ((E.page 1).X (p,q')) :=
      C.firstPage_zero_high_weight (j+m) ((j:ℤ)+q) p q' hmax (by push_cast at hp ⊢; omega)
    exact shatter_subsingleton_spectral_succ E 1 le_rfl (p,q')

/-- The full weight bound for a graded cochain family whose nonzero
cohomology weights are bounded above, once its complementary
Koszul total is known to have weight at most d. -/
theorem weight_bound [CharP F 2] (B d : ℤ)
    (hB : ∀ (j : ℕ) (q : ℤ), Nontrivial ((C.P j).homology q) → (j:ℤ)+q≤B)
    (hfull : ∀ (j : ℕ) (q : ℤ), d < (j:ℤ)+q → Subsingleton ((C.bicomplex j).total.homology q)) :
    ∀ (j : ℕ) (q : ℤ), d < (j:ℤ)+q → Subsingleton ((C.P j).homology q) := by
  intro j q hd
  by_contra hn
  obtain ⟨j₀,q₀,hnt,hmax⟩ := shatter_exists_max_weight (P:=fun j q => (C.P j).homology q)
    B hB ⟨j,q,not_subsingleton_iff_nontrivial.mp hn⟩
  have hle : (j:ℤ)+q ≤ (j₀:ℤ)+q₀ := by
    by_contra! hlt
    exact hn (hmax j q hlt)
  have hs := C.maximal_weight_survives j₀ q₀ hnt hmax
  exact (not_subsingleton_iff_nontrivial.mpr hs) (hfull _ _ (by push_cast; omega))

/-- If every complementary form acts by zero, the complementary
Koszul horizontal differential is identically zero. -/
theorem horizontal_zero [CharP F 2] (hzero : ∀ i k, C.mul i k = 0) (N : ℕ)
    (x : (C.bicomplex N).Array) : (C.bicomplex N).h x=0 := by
  funext p q
  apply Subtype.ext
  funext e k I
  cases k with
  | zero => rfl
  | succ k =>
    change ∑ i ∈ univ \ I, (C.mul i k).f q ((x (p-1) q).1 (e+1) k (insert i I)) = 0
    apply sum_eq_zero
    intro i hi
    rw [hzero]
    rfl

/-- A column is a retract of the total when the horizontal
differential vanishes. The inclusion and projection are cochain
maps, so a nonzero column cohomology group is not lost in the total. -/
theorem nontrivial_total_of_zero_horizontal [CharP F 2] (hzero : ∀ i k, C.mul i k=0)
    (N : ℕ) (p n : ℤ) (hn : Nontrivial (((C.bicomplex N).column p).homology n)) :
    Nontrivial ((C.bicomplex N).total.homology n) := by
  let B := C.bicomplex N
  let inc : B.column p ⟶ B.total :=
    { f := fun n => ModuleCat.ofHom
        { toFun := fun x => ⟨x.1,x.2.1⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      comm' := by
        intro n m hnm
        have hem : n+1=m := hnm
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change B.ColumnDiag p n at x
        apply Subtype.ext
        change (B.total.d n m ⟨x.1,x.2.1⟩).1 = ((B.column p).d n m x).1
        have h₁ := B.total_d_apply hem (⟨x.1,x.2.1⟩ : B.Diag n)
        have h₂ := B.column_d_apply p hem x
        rw [h₁,h₂]
        change B.v x.1+B.h x.1=B.v x.1
        rw [C.horizontal_zero hzero N,add_zero] }
  have hproj (n : ℤ) (x : B.Diag n) : B.project p x.1 ∈ B.ColumnDiag p n :=
    B.project_diag p x.2
  let proj : B.total ⟶ B.column p :=
    { f := fun n => ModuleCat.ofHom ((B.project p).comp (B.Diag n).subtype |>.codRestrict _
        (fun x => hproj n x))
      comm' := by
        intro n m hnm
        have hem : n+1=m := hnm
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change B.Diag n at x
        apply Subtype.ext
        change ((B.column p).d n m ⟨B.project p x.1,hproj n x⟩).1 =
          B.project p (B.total.d n m x).1
        have h₁ := B.column_d_apply p hem (⟨B.project p x.1,hproj n x⟩ : B.ColumnDiag p n)
        have h₂ := B.total_d_apply hem x
        rw [h₁,h₂]
        change B.v (B.project p x.1)=B.project p (B.v x.1+B.h x.1)
        rw [C.horizontal_zero hzero N,add_zero,B.project_v] }
  have hi : inc ≫ proj=𝟙 _ := by
    ext q : 2
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact B.project_column_eq p q x
  have hih := congrArg (fun f => homologyMap f n) hi
  rw [homologyMap_comp,homologyMap_id] at hih
  let : Nontrivial ((B.column p).homology n) := hn
  have hfun : Function.Injective (homologyMap inc n).hom := by
    intro x y hxy
    have hx := ConcreteCategory.congr_hom hih x
    have hy := ConcreteCategory.congr_hom hih y
    change (homologyMap proj n) ((homologyMap inc n) x)=x at hx
    change (homologyMap proj n) ((homologyMap inc n) y)=y at hy
    exact hx.symm.trans ((congrArg (homologyMap proj n).hom hxy).trans hy)
  exact hfun.nontrivial

/-- Under zero complementary action any partial cohomology class survives
in the full complementary total, at the top exterior column. -/
theorem nontrivial_total_of_zero_mul [CharP F 2] (hzero : ∀ i k, C.mul i k=0)
    (j : ℕ) (q : ℤ) (h : Nontrivial ((C.P j).homology q)) :
    Nontrivial ((C.bicomplex (j+Fintype.card J)).total.homology (-(Fintype.card J:ℤ)+q)) := by
  let : Nontrivial (((C.bicomplex (j+Fintype.card J)).filtration.spectralSequence.page 1).X
      (-(Fintype.card J:ℤ),q)) := C.firstPage_nontrivial_top j q h
  exact C.nontrivial_total_of_zero_horizontal hzero _ _ _
    (((C.bicomplex (j+Fintype.card J)).firstPageColumnEquiv (-(Fintype.card J:ℤ)) q).injective.nontrivial)

end ShatterGradedCochains

namespace ShatterRestrictionCochains

variable {ι : Type w} [Fintype ι] [DecidableEq ι] {J : Type z} [Fintype J] [DecidableEq J]
    {L : Type*} [CharP F 2] (C : ShatterRestrictionCochains ι F)

/-- The partial Koszul total with its degree-one multiplication
operators forms the graded cochain input for the complementary Koszul
complex. -/
def partialKoszulGraded (b : J → ι → F) (c : L → ι → F) : ShatterGradedCochains F L where
  P k := (C.linearKoszulBicomplex b k).total
  mul i k := (C.linearKoszulMul b (c i) k).totalMap
  commute i j k := C.linearKoszulMul_totalMap_commute b (c j) (c i) k

end ShatterRestrictionCochains

end TopComb.AlgebraicHelly
