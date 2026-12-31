import RandomThresholds.LocalGlobalRelativeRoles
import RandomThresholds.LocalGlobalRootedAtlasEntropy

/-! The actual finite top-code family for weighted child tuples.
All distinct-original-role counts W are included. Relative role
position costs and optional root tags contribute only logarithmic
entropy per excess role. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace RandomThresholds
open Finset PlanarEnumeration Pruning
open scoped Classical
noncomputable section

abbrev RelativeRoleCount (q D : ℕ) := {W : Fin (q+D+1) // q≤W.val}

abbrev RelativeMarkedAtlas (q D L b : ℕ) :=
  Σ W : RelativeRoleCount q D,
    BoundedMarkedAtlas q W.val.val D × RelativeRoleCode W.val.val q L × (Fin b→Fin W.val.val)

abbrev RelativeOrdinaryAtlas (q D L b : ℕ) :=
  Σ W : RelativeRoleCount q D,
    BoundedOrdinaryAtlas q W.val.val D × RelativeRoleCode W.val.val q L × (Fin b→Fin W.val.val)

def relativeMarkedAtlasOf {q D L b W : ℕ}
    (hW : q≤W) (hW' : W≤q+D)
    (A : BoundedMarkedAtlas q W D) (R : RelativeRoleCode W q L) (tag : Fin b→Fin W) :
    RelativeMarkedAtlas q D L b :=
  ⟨⟨⟨W,by omega⟩,hW⟩,A,R,tag⟩

def relativeOrdinaryAtlasOf {q D L b W : ℕ}
    (hW : q≤W) (hW' : W≤q+D)
    (A : BoundedOrdinaryAtlas q W D) (R : RelativeRoleCode W q L) (tag : Fin b→Fin W) :
    RelativeOrdinaryAtlas q D L b :=
  ⟨⟨⟨W,by omega⟩,hW⟩,A,R,tag⟩

def relativeMarkedAtlasTriangles {q D L b n : ℕ} {ι κ : Type*}
    (A : RelativeMarkedAtlas q D L b)
    (C : κ→TestedCandidate (Fin n) ι) (x : Fin q→κ×Fin n) : Finset (Finset (Fin n)) :=
  boundedMarkedTriangles A.2.1 (childRoleDecode A.2.2.1 C x)

def relativeOrdinaryAtlasTriangles {q D L b n : ℕ} {ι κ : Type*}
    (A : RelativeOrdinaryAtlas q D L b)
    (C : κ→TestedCandidate (Fin n) ι) (x : Fin q→κ×Fin n) : Finset (Finset (Fin n)) :=
  boundedOrdinaryTriangles A.2.1 (childRoleDecode A.2.2.1 C x)

def relativeMarkedAtlasTag {q D L b n : ℕ} {ι κ : Type*}
    (A : RelativeMarkedAtlas q D L b)
    (C : κ→TestedCandidate (Fin n) ι) (x : Fin q→κ×Fin n) : Finset (Fin n) :=
  rootAtlasTag A.2.2.2 (childRoleDecode A.2.2.1 C x)

def relativeOrdinaryAtlasTag {q D L b n : ℕ} {ι κ : Type*}
    (A : RelativeOrdinaryAtlas q D L b)
    (C : κ→TestedCandidate (Fin n) ι) (x : Fin q→κ×Fin n) : Finset (Fin n) :=
  rootAtlasTag A.2.2.2 (childRoleDecode A.2.2.1 C x)

theorem relativeMarkedAtlasOf_triangles {q D L b W n : ℕ} {ι κ : Type*}
    (hW : q≤W) (hW' : W≤q+D) (A : BoundedMarkedAtlas q W D)
    (R : RelativeRoleCode W q L) (tag : Fin b→Fin W)
    (C : κ→TestedCandidate (Fin n) ι) (x : Fin q→κ×Fin n) :
    relativeMarkedAtlasTriangles (relativeMarkedAtlasOf hW hW' A R tag) C x =
      boundedMarkedTriangles A (childRoleDecode R C x) := rfl

theorem relativeOrdinaryAtlasOf_triangles {q D L b W n : ℕ} {ι κ : Type*}
    (hW : q≤W) (hW' : W≤q+D) (A : BoundedOrdinaryAtlas q W D)
    (R : RelativeRoleCode W q L) (tag : Fin b→Fin W)
    (C : κ→TestedCandidate (Fin n) ι) (x : Fin q→κ×Fin n) :
    relativeOrdinaryAtlasTriangles (relativeOrdinaryAtlasOf hW hW' A R tag) C x =
      boundedOrdinaryTriangles A (childRoleDecode R C x) := rfl

theorem relativeMarkedAtlasOf_tag {q D L b W n : ℕ} {ι κ : Type*}
    (hW : q≤W) (hW' : W≤q+D) (A : BoundedMarkedAtlas q W D)
    (R : RelativeRoleCode W q L) (tag : Fin b→Fin W)
    (C : κ→TestedCandidate (Fin n) ι) (x : Fin q→κ×Fin n) :
    relativeMarkedAtlasTag (relativeMarkedAtlasOf hW hW' A R tag) C x =
      rootAtlasTag tag (childRoleDecode R C x) := rfl

theorem relativeOrdinaryAtlasOf_tag {q D L b W n : ℕ} {ι κ : Type*}
    (hW : q≤W) (hW' : W≤q+D) (A : BoundedOrdinaryAtlas q W D)
    (R : RelativeRoleCode W q L) (tag : Fin b→Fin W)
    (C : κ→TestedCandidate (Fin n) ι) (x : Fin q→κ×Fin n) :
    relativeOrdinaryAtlasTag (relativeOrdinaryAtlasOf hW hW' A R tag) C x =
      rootAtlasTag tag (childRoleDecode R C x) := rfl

theorem relativeAtlas_count {ν : ℝ} (hν : 1≤ν) (q D L b : ℕ) (hD : 1≤D)
    (F : RelativeRoleCount q D→Type) [∀ W,Finite (F W)]
    (hF : ∀ W, (Nat.card (F W):ℝ)≤ν^q*Real.exp
      ((36+Real.log ν)*(D:ℝ)*(1+Real.log (((q+D:ℕ):ℝ)+2)))) :
    (Nat.card (Σ W : RelativeRoleCount q D,
      F W × RelativeRoleCode W.val.val q L × (Fin b→Fin W.val.val)):ℝ)≤
      ν^q*Real.exp ((40+(b:ℝ)+Real.log ν)*(D:ℝ)*(1+Real.log (((max (q+D) L:ℕ):ℝ)+2))) := by
  let X := ((max (q+D) L:ℕ):ℝ)+2
  let Y := ν^q*Real.exp ((36+Real.log ν)*(D:ℝ)*(1+Real.log X))
  let A := fun W : RelativeRoleCount q D=>F W × RelativeRoleCode W.val.val q L × (Fin b→Fin W.val.val)
  letI (W : RelativeRoleCount q D) : Fintype (F W) := Fintype.ofFinite _
  have hX : 1≤X := by dsimp [X]; linarith [Nat.cast_nonneg (α:=ℝ) (max (q+D) L)]
  have hX2 : 2≤X := by dsimp [X]; linarith [Nat.cast_nonneg (α:=ℝ) (max (q+D) L)]
  have hlogX := Real.log_nonneg hX
  have hlogν := Real.log_nonneg hν
  have hY : 0≤Y := by dsimp [Y]; positivity
  have hWcard : (Fintype.card (RelativeRoleCount q D):ℝ)≤X^D := by
    have h : Fintype.card (RelativeRoleCount q D)≤q+D+1 :=
      (Fintype.card_le_of_injective Subtype.val
        (show Function.Injective (Subtype.val : RelativeRoleCount q D→Fin (q+D+1)) from Subtype.val_injective)).trans_eq (Fintype.card_fin _)
    have h' : (Fintype.card (RelativeRoleCount q D):ℝ)≤((q+D+1:ℕ):ℝ) := by exact_mod_cast h
    have hx : ((q+D+1:ℕ):ℝ)≤X := by
      dsimp [X]
      exact_mod_cast (show q+D+1≤max (q+D) L+2 by omega)
    exact h'.trans (hx.trans (le_self_pow₀ hX (by omega)))
  have hlocal (W : RelativeRoleCount q D) : (Fintype.card (A W):ℝ)≤Y*X^(3*D+b*D) := by
    let w := W.val.val
    have hw : w≤q+D := by dsimp [w]; omega
    have hq : q≤w := W.property
    have hwD : w-q≤D := by omega
    have hbase : (w:ℝ)≤X := by
      have h := hw.trans (le_max_left (q+D) L)
      have h' : (w:ℝ)≤max (q+D) L := by exact_mod_cast h
      dsimp [X]; linarith
    have hL : (L:ℝ)≤X := by
      have hl : (L:ℝ)≤max (q+D) L := by exact_mod_cast le_max_right (q+D) L
      dsimp [X]; linarith
    have hb2 : (w:ℝ)*(w:ℝ)+1≤X^2 := by
      have hw2 : (w:ℝ)+2≤X := by
        have h := hw.trans (le_max_left (q+D) L)
        dsimp [X]; exact add_le_add_left (by exact_mod_cast h) _
      nlinarith [sq_nonneg (w:ℝ), mul_nonneg (show 0≤(w:ℝ) by positivity) (show 0≤X-(w:ℝ)-2 by linarith)]
    have hF' : (Fintype.card (F W):ℝ)≤Y := by
      rw [← Nat.card_eq_fintype_card]
      refine (hF W).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add_right
      apply Real.log_le_log (by positivity)
      dsimp [X]
      exact add_le_add_left (by exact_mod_cast le_max_left (q+D) L) _
    have hR : (Fintype.card (RelativeRoleCode w q L):ℝ)≤X^(3*D) := by
      rw [← Nat.card_eq_fintype_card]
      have hr : (Nat.card (RelativeRoleCode w q L):ℝ)≤((w:ℝ)*(w:ℝ)+1)^(w-q)*(L:ℝ)^(w-q) := by
        exact_mod_cast relativeRoleCode_card w q L
      calc
        _≤ (X^2)^D*X^D := hr.trans (by
          apply mul_le_mul
          · exact (pow_le_pow_left₀ (by positivity) hb2 _).trans (pow_le_pow_right₀ (one_le_pow₀ hX) hwD)
          · exact (pow_le_pow_left₀ (by positivity) hL _).trans (pow_le_pow_right₀ hX hwD)
          · positivity
          · positivity)
        _=_ := by rw [← pow_mul,← pow_add,show 2*D+D=3*D by omega]
    have htag : (Fintype.card (Fin b→Fin w):ℝ)≤X^(b*D) := by
      simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
      exact (pow_le_pow_left₀ (by positivity) hbase _).trans (pow_le_pow_right₀ hX (by nlinarith))
    change (Fintype.card (F W × RelativeRoleCode w q L × (Fin b→Fin w)):ℝ)≤_
    rw [Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul]
    exact (mul_le_mul hF' (mul_le_mul hR htag (by positivity) (by positivity)) (by positivity) hY).trans_eq
      (by rw [← pow_add])
  have hxpow : X^(D+(3*D+b*D))=Real.exp ((4+(b:ℝ))*(D:ℝ)*Real.log X) := by
    calc
      _=(Real.exp (Real.log X))^(D+(3*D+b*D)) := by rw [Real.exp_log (by positivity)]
      _=_ := by rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
  change (Nat.card (Σ W,A W):ℝ)≤_
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma,Nat.cast_sum]
  calc
    _≤∑ _W : RelativeRoleCount q D,Y*X^(3*D+b*D) := sum_le_sum fun W _=>hlocal W
    _=(Fintype.card (RelativeRoleCount q D):ℝ)*(Y*X^(3*D+b*D)) := by simp [nsmul_eq_mul]
    _≤X^D*(Y*X^(3*D+b*D)) := mul_le_mul_of_nonneg_right hWcard (by positivity)
    _=Y*X^(D+(3*D+b*D)) := by rw [pow_add]; ring
    _=ν^q*Real.exp ((36+Real.log ν)*(D:ℝ)*(1+Real.log X)+(4+(b:ℝ))*(D:ℝ)*Real.log X) := by
      rw [hxpow,Real.exp_add]; dsimp [Y]; ring
    _≤_ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      change _≤(40+(b:ℝ)+Real.log ν)*(D:ℝ)*(1+Real.log X)
      nlinarith [Nat.cast_nonneg (α:=ℝ) D, Nat.cast_nonneg (α:=ℝ) b]

theorem relativeMarkedAtlas_count {t ν : ℝ} (ht : 0<t) (ht' : t<1/2)
    (hν : ν=(fuseZ t)⁻¹) (hν1 : 1≤ν) (q D L b : ℕ) (hD : 1≤D) :
    (Nat.card (RelativeMarkedAtlas q D L b):ℝ)≤
      ν^q*Real.exp ((40+(b:ℝ)+Real.log ν)*(D:ℝ)*(1+Real.log (((max (q+D) L:ℕ):ℝ)+2))) :=
  relativeAtlas_count hν1 q D L b hD (fun W=>BoundedMarkedAtlas q W.val.val D)
    (fun _W=>boundedMarkedAtlas_count ht ht' hν hν1 q _ D hD)

theorem relativeOrdinaryAtlas_count (q D L b : ℕ) (hD : 1≤D) :
    (Nat.card (RelativeOrdinaryAtlas q D L b):ℝ)≤
      (256/27:ℝ)^q*Real.exp ((40+(b:ℝ)+Real.log (256/27))*(D:ℝ)*(1+Real.log (((max (q+D) L:ℕ):ℝ)+2))) :=
  relativeAtlas_count (by norm_num) q D L b hD (fun W=>BoundedOrdinaryAtlas q W.val.val D)
    (fun _W=>boundedOrdinaryAtlas_count q _ D hD)

#print axioms relativeMarkedAtlasOf_triangles
#print axioms relativeOrdinaryAtlasOf_triangles
#print axioms relativeMarkedAtlasOf_tag
#print axioms relativeOrdinaryAtlasOf_tag
#print axioms relativeMarkedAtlas_count
#print axioms relativeOrdinaryAtlas_count
end
end RandomThresholds
