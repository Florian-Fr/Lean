import RandomThresholds.LocalAtlasCode
import RandomThresholds.LocalGlobalAtlasScalar

/-! Concrete finite families of variable literal atlas codes, including
every permitted distribution of sheet sizes, marks and erasures.
The role overhead alone pays their parameter multiplicity. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace RandomThresholds
open Finset PlanarEnumeration Pruning
open scoped Classical
noncomputable section

abbrev RawAtlasParameter (q D : ℕ) :=
  Σ m : Fin (D+1), Fin (D+1) × Fin (D+1) ×
    (Fin m.val → Fin (q+D+1)) × (Fin m.val → Fin (D+1)) × (Fin m.val → Fin (D+1))

namespace RawAtlasParameter
variable {q D : ℕ}
def sheets (p : RawAtlasParameter q D) : ℕ := p.1.val
def extra (p : RawAtlasParameter q D) : ℕ := p.2.1.val
def restore (p : RawAtlasParameter q D) : ℕ := p.2.2.1.val
def sizes (p : RawAtlasParameter q D) (i : Fin p.sheets) : ℕ := (p.2.2.2.1 i).val
def marks (p : RawAtlasParameter q D) (i : Fin p.sheets) : ℕ := (p.2.2.2.2.1 i).val
def erase (p : RawAtlasParameter q D) (i : Fin p.sheets) : ℕ := (p.2.2.2.2.2 i).val
def roles (p : RawAtlasParameter q D) : ℕ := (∑ i,p.sizes i)+p.extra

def Valid (p : RawAtlasParameter q D) (W : ℕ) : Prop :=
  p.roles≤q+D ∧ p.roles-W≤D ∧ (∑ i,p.marks i)≤D ∧
    (∑ i,p.erase i)+p.restore≤D ∧ (∀ i,3 ≤ p.sizes i)
end RawAtlasParameter

abbrev BoundedAtlasParameter (q W D : ℕ) := {p : RawAtlasParameter q D // p.Valid W}

abbrev BoundedMarkedAtlas (q W D : ℕ) :=
  Σ p : BoundedAtlasParameter q W D,
    LocalMarkedAtlas p.val.sheets p.val.extra W p.val.restore p.val.sizes p.val.marks p.val.erase

abbrev BoundedOrdinaryAtlas (q W D : ℕ) :=
  Σ p : BoundedAtlasParameter q W D,
    LocalOrdinaryAtlas p.val.sheets p.val.extra W p.val.restore p.val.sizes p.val.erase

def boundedMarkedTriangles {q W D n : ℕ} (A : BoundedMarkedAtlas q W D)
    (l : Fin W→Fin n) : Finset (Finset (Fin n)) :=
  localMarkedAtlasTriangles A.2 l

def boundedOrdinaryTriangles {q W D n : ℕ} (A : BoundedOrdinaryAtlas q W D)
    (l : Fin W→Fin n) : Finset (Finset (Fin n)) :=
  localOrdinaryAtlasTriangles A.2 l

/-- Embed any particular local chart allocation into the finite
parameter family, preserving all sizes and actual decoded triangles. -/
def boundedParameterOf (q W D m extra restore : ℕ)
    (sizes marks erase : Fin m→ℕ)
    (hm : m≤D) (he : extra≤D) (hr : restore≤D)
    (hsize : (∑ i,sizes i)+extra≤q+D)
    (hrep : (∑ i,sizes i)+extra-W≤D)
    (hmark : (∑ i,marks i)≤D) (herase : (∑ i,erase i)+restore≤D)
    (h3 : ∀ i,3 ≤ sizes i) : BoundedAtlasParameter q W D :=
  ⟨⟨⟨m,by omega⟩,⟨extra,by omega⟩,⟨restore,by omega⟩,
      (fun i=>⟨sizes i,by have h:=single_le_sum (f:=sizes) (fun _ _=>Nat.zero_le _) (mem_univ i); omega⟩),
      (fun i=>⟨marks i,by have h:=single_le_sum (f:=marks) (fun _ _=>Nat.zero_le _) (mem_univ i); omega⟩),
      (fun i=>⟨erase i,by have h:=single_le_sum (f:=erase) (fun _ _=>Nat.zero_le _) (mem_univ i); omega⟩)⟩,
    ⟨hsize,hrep,hmark,herase,h3⟩⟩

/-- Actual insertion of an arbitrary admissible marked code. -/
def boundedMarkedOf {q W D m extra restore : ℕ} {sizes marks erase : Fin m→ℕ}
    (A : LocalMarkedAtlas m extra W restore sizes marks erase)
    (hm : m≤D) (he : extra≤D) (hr : restore≤D)
    (hsize : (∑ i,sizes i)+extra≤q+D) (hrep : (∑ i,sizes i)+extra-W≤D)
    (hmark : (∑ i,marks i)≤D) (herase : (∑ i,erase i)+restore≤D)
    (h3 : ∀ i,3 ≤ sizes i) : BoundedMarkedAtlas q W D :=
  ⟨boundedParameterOf q W D m extra restore sizes marks erase hm he hr hsize hrep hmark herase h3,A⟩

theorem boundedMarkedOf_decode {q W D m extra restore n : ℕ} {sizes marks erase : Fin m→ℕ}
    (A : LocalMarkedAtlas m extra W restore sizes marks erase)
    (hm : m≤D) (he : extra≤D) (hr : restore≤D)
    (hsize : (∑ i,sizes i)+extra≤q+D) (hrep : (∑ i,sizes i)+extra-W≤D)
    (hmark : (∑ i,marks i)≤D) (herase : (∑ i,erase i)+restore≤D)
    (h3 : ∀ i,3 ≤ sizes i) (l : Fin W→Fin n) :
    boundedMarkedTriangles (boundedMarkedOf (q:=q) (D:=D) A hm he hr hsize hrep hmark herase h3) l =
      localMarkedAtlasTriangles A l := rfl

def boundedOrdinaryOf {q W D m extra restore : ℕ} {sizes erase : Fin m→ℕ}
    (A : LocalOrdinaryAtlas m extra W restore sizes erase)
    (hm : m≤D) (he : extra≤D) (hr : restore≤D)
    (hsize : (∑ i,sizes i)+extra≤q+D) (hrep : (∑ i,sizes i)+extra-W≤D)
    (herase : (∑ i,erase i)+restore≤D) (h3 : ∀ i,3 ≤ sizes i) :
    BoundedOrdinaryAtlas q W D :=
  ⟨boundedParameterOf q W D m extra restore sizes (fun _=>0) erase hm he hr hsize hrep
      (by simp) herase h3,A⟩

theorem boundedOrdinaryOf_decode {q W D m extra restore n : ℕ} {sizes erase : Fin m→ℕ}
    (A : LocalOrdinaryAtlas m extra W restore sizes erase)
    (hm : m≤D) (he : extra≤D) (hr : restore≤D)
    (hsize : (∑ i,sizes i)+extra≤q+D) (hrep : (∑ i,sizes i)+extra-W≤D)
    (herase : (∑ i,erase i)+restore≤D) (h3 : ∀ i,3 ≤ sizes i) (l : Fin W→Fin n) :
    boundedOrdinaryTriangles (boundedOrdinaryOf (q:=q) (D:=D) A hm he hr hsize hrep herase h3) l =
      localOrdinaryAtlasTriangles A l := rfl

theorem rawAtlasParameter_card (q D : ℕ) (hD : 1≤D) :
    Nat.card (RawAtlasParameter q D)≤(q+D+2)^(6*D) := by
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  have hbase : D+1≤q+D+2 := by omega
  let X := (q+D+2)
  have hX : 1≤X := by dsimp [X]; omega
  have hf (m : Fin (D+1)) :
      Fintype.card (Fin (D+1) × Fin (D+1) ×
      (Fin m.val→Fin (q+D+1)) × (Fin m.val→Fin (D+1)) × (Fin m.val→Fin (D+1))) ≤ X^(2+3*D) := by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun]
    have h1 : (D+1)≤X := by dsimp [X]; omega
    have h2 : q+D+1≤X := by dsimp [X]; omega
    have hm : m.val≤D := by omega
    calc
      _ ≤ X*(X*(X^D*(X^D*X^D))) := by
        gcongr
      _ = _ := by ring
  calc
    _ ≤ ∑ _m : Fin (D+1), X^(2+3*D) := sum_le_sum fun m _=>hf m
    _ = (D+1)*X^(2+3*D) := by simp
    _ ≤ X*X^(2+3*D) := Nat.mul_le_mul_right _ hbase
    _ = X^(3+3*D) := by rw [show 3+3*D=(2+3*D)+1 by omega,pow_succ]; ring
    _ ≤ X^(6*D) := pow_le_pow_right₀ hX (by omega)

theorem boundedAtlasParameter_card (q W D : ℕ) (hD : 1≤D) :
    Nat.card (BoundedAtlasParameter q W D)≤(q+D+2)^(6*D) :=
  (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans (rawAtlasParameter_card q D hD)

/-- All allocation choices multiply the sharp atlas count by at
most a polynomial to the power 6D. -/
theorem boundedAtlas_sigma_count {q W D : ℕ} (hD : 1≤D) {ν : ℝ} (hν : 1≤ν)
    (F : BoundedAtlasParameter q W D→Type) [∀ p,Finite (F p)]
    (hF : ∀ p, (Nat.card (F p):ℝ)≤ν^q*
      Real.exp ((30+Real.log ν)*(D:ℝ)*(1+Real.log ((p.val.roles:ℝ)+2)))) :
    (Nat.card (Σ p,F p):ℝ)≤ν^q*
      Real.exp ((36+Real.log ν)*(D:ℝ)*(1+Real.log (((q+D:ℕ):ℝ)+2))) := by
  let x := ((q+D:ℕ):ℝ)+2
  let A := ν^q*Real.exp ((30+Real.log ν)*(D:ℝ)*(1+Real.log x))
  letI (p : BoundedAtlasParameter q W D) : Fintype (F p) := Fintype.ofFinite _
  have hν0 : 0<ν := by linarith
  have hlogν : 0≤Real.log ν := Real.log_nonneg hν
  have hx : 1≤x := by dsimp [x]; linarith [Nat.cast_nonneg (α:=ℝ) (q+D)]
  have hlogx : 0≤Real.log x := Real.log_nonneg hx
  have hA : 0≤A := by dsimp [A]; positivity
  have hcount (p : BoundedAtlasParameter q W D) : (Fintype.card (F p):ℝ)≤A := by
    rw [← Nat.card_eq_fintype_card]
    refine (hF p).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add_right
    apply Real.log_le_log (by positivity)
    exact add_le_add_left (by exact_mod_cast p.property.1) _
  have hp : (Fintype.card (BoundedAtlasParameter q W D):ℝ)≤x^(6*D) := by
    rw [← Nat.card_eq_fintype_card]
    dsimp [x]
    exact_mod_cast boundedAtlasParameter_card q W D hD
  have hxpow : x^(6*D)=Real.exp ((6*(D:ℝ))*Real.log x) := by
    calc
      _ = (Real.exp (Real.log x))^(6*D) := by rw [Real.exp_log (by positivity)]
      _ = _ := by rw [← Real.exp_nat_mul]; push_cast; rfl
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma,Nat.cast_sum]
  calc
    _ ≤ ∑ _p : BoundedAtlasParameter q W D,A := sum_le_sum fun p _=>hcount p
    _ = (Fintype.card (BoundedAtlasParameter q W D):ℝ)*A := by simp [nsmul_eq_mul]
    _ ≤ x^(6*D)*A := mul_le_mul_of_nonneg_right hp hA
    _ = ν^q*Real.exp ((6*(D:ℝ))*Real.log x+(30+Real.log ν)*(D:ℝ)*(1+Real.log x)) := by
      rw [hxpow,Real.exp_add]; dsimp [A]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      nlinarith [Nat.cast_nonneg (α:=ℝ) D]

noncomputable instance finiteBoundedMarkedAtlas (q W D : ℕ) :
    Finite (BoundedMarkedAtlas q W D) := by
  let K := BoundedAtlasParameter q W D
  let F := fun p : K =>
    LocalMarkedAtlas p.val.sheets p.val.extra W p.val.restore p.val.sizes p.val.marks p.val.erase
  letI (p : K) (i : Fin p.val.sheets) : Finite (RootedSphereClass (Fin (p.val.sizes i))) := finiteRootedSphereClass _
  letI (p : K) : Finite (F p) := by dsimp [F]; infer_instance
  change Finite (Σ p,F p)
  infer_instance

noncomputable instance finiteBoundedOrdinaryAtlas (q W D : ℕ) :
    Finite (BoundedOrdinaryAtlas q W D) := by
  let K := BoundedAtlasParameter q W D
  let F := fun p : K =>
    LocalOrdinaryAtlas p.val.sheets p.val.extra W p.val.restore p.val.sizes p.val.erase
  letI (p : K) (i : Fin p.val.sheets) : Finite (RootedSphereClass (Fin (p.val.sizes i))) := finiteRootedSphereClass _
  letI (p : K) : Finite (F p) := by dsimp [F]; infer_instance
  change Finite (Σ p,F p)
  infer_instance

theorem boundedMarkedAtlas_count {t ν : ℝ} (ht : 0<t) (ht' : t<1/2)
    (hν : ν=(fuseZ t)⁻¹) (hν1 : 1≤ν) (q W D : ℕ) (hD : 1≤D) :
    (Nat.card (BoundedMarkedAtlas q W D):ℝ)≤ν^q*
      Real.exp ((36+Real.log ν)*(D:ℝ)*(1+Real.log (((q+D:ℕ):ℝ)+2))) := by
  let K := BoundedAtlasParameter q W D
  let F := fun p : K =>
    LocalMarkedAtlas p.val.sheets p.val.extra W p.val.restore p.val.sizes p.val.marks p.val.erase
  letI (p : K) (i : Fin p.val.sheets) : Finite (RootedSphereClass (Fin (p.val.sizes i))) := finiteRootedSphereClass _
  letI (p : K) : Finite (F p) := by dsimp [F]; infer_instance
  apply boundedAtlas_sigma_count hD hν1 F
  intro p
  obtain ⟨hq,hw,hj,hb,_⟩ := p.property
  exact atlas_count_scalar_uniform hν1 q p.val.roles W _ _ D hq hw hj hb
    (localMarkedAtlas_count ht ht' hν hν1 _ _ W _ _ _ _)

theorem boundedOrdinaryAtlas_count (q W D : ℕ) (hD : 1≤D) :
    (Nat.card (BoundedOrdinaryAtlas q W D):ℝ)≤(256/27:ℝ)^q*
      Real.exp ((36+Real.log (256/27))*(D:ℝ)*(1+Real.log (((q+D:ℕ):ℝ)+2))) := by
  let K := BoundedAtlasParameter q W D
  let F := fun p : K =>
    LocalOrdinaryAtlas p.val.sheets p.val.extra W p.val.restore p.val.sizes p.val.erase
  letI (p : K) (i : Fin p.val.sheets) : Finite (RootedSphereClass (Fin (p.val.sizes i))) := finiteRootedSphereClass _
  letI (p : K) : Finite (F p) := by dsimp [F]; infer_instance
  apply boundedAtlas_sigma_count hD (by norm_num) F
  intro p
  obtain ⟨hq,hw,hj,hb,h3⟩ := p.property
  apply atlas_count_scalar_uniform (by norm_num) q p.val.roles W 0 _ D hq hw (Nat.zero_le _) hb
  simpa only [pow_zero,mul_one,F,RawAtlasParameter.roles] using localOrdinaryAtlas_count _ _ W _ p.val.sizes p.val.erase h3

#print axioms boundedMarkedAtlas_count
#print axioms boundedOrdinaryAtlas_count
#print axioms boundedMarkedOf_decode
#print axioms boundedOrdinaryOf_decode
#print axioms boundedAtlasParameter_card
end
end RandomThresholds
