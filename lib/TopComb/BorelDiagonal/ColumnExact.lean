module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import TopComb.BorelDiagonal.LocalDual

/-!
# Column exactness from local cohomology

For a nonempty face `S`, the cochains on the faces of `T` containing `S` form a complex with only
the top trace as possible cohomology (`TopComb.BorelDiagonal.LocalProduct.global_exact`). Such a
complex admits an explicit contraction onto a trace-one cocycle
(`TopComb.BorelDiagonal.LocalProduct.linear_contraction`), and the tensor square of a contractible
complex of this kind is exact away from the product of the traces
(`TopComb.BorelDiagonal.LocalProduct.tensor_exact`). Applied to the supported products of local face
cochains this gives:

*  `TopComb.BorelDiagonal.LocalProduct.columnExact_of_localCohomology`,
  `TopComb.BorelDiagonal.LocalProduct.columnExact_of_localHomology`: local (co)homology, facet
  purity and even ridges imply column exactness;
*  `TopComb.BorelDiagonal.LocalProduct.no_full_simplex_of_localHomology`: under these hypotheses no
  almost-disjoint augmented chain map from the full simplex with `d + 2` vertices is supported on
  `T`.
-/

@[expose] public section

/-! Exact supported product cohomology from shifted local link homology. -/

noncomputable section
open Finset
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal

namespace LocalProduct

variable {V : Type*} [DecidableEq V] [Fintype V]
variable {T : Set (Finset V)} {S : Finset V}

/-- Normalize to the actual faces containing the fixed nonempty common face. -/
abbrev Active (T : Set (Finset V)) (S : Finset V) := {s : Finset V // s∈T ∧ S⊆s}
/-- The faces of `T` containing `S` form a finite type. -/
noncomputable local instance : Fintype (Active T S) := Fintype.ofFinite _

/-- Cochains of a single face variable on the faces of `T` containing `S`. -/
abbrev C (T : Set (Finset V)) (S : Finset V) := Active T S → F

/-- The extension by zero of a cochain on the faces containing `S`. -/
def ext (p : C T S) (s : Finset V) : F :=
 if h : s∈T ∧ S⊆s then p ⟨s,h⟩ else 0

omit [Fintype V] in
theorem ext_active (p : C T S) (s : Active T S) : ext p s.val = p s := by
 rw [ext,dite_eq_left s.property]

omit [Fintype V] in
theorem ext_add (p q : C T S) (s : Finset V) : ext (p+q) s = ext p s + ext q s := by
 classical
 by_cases h : s∈T ∧ S⊆s <;> simp [ext,h,Pi.add_apply]

omit [Fintype V] in
theorem ext_smul (a : F) (p : C T S) (s : Finset V) : ext (a • p) s = a * ext p s := by
 classical
 by_cases h : s∈T ∧ S⊆s <;> simp [ext,h,Pi.smul_apply,smul_eq_mul]

omit [Fintype V] in
theorem ext_support (p : C T S) : OneSupport S (ext p) := by
 intro s hs
 simp [ext,hs]

/-- The coboundary of cochains on the faces of `T` containing `S`. -/
def D : C T S →ₗ[F] C T S where
 toFun p s := oneDelta (ext p) s.val
 map_add' p q := by
  funext s
  simp only [oneDelta,ext_add,Finset.sum_add_distrib,Pi.add_apply]
 map_smul' a p := by
  funext s
  simp only [oneDelta,ext_smul,Finset.mul_sum,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]

omit [Fintype V] in
theorem ext_D_on (p : C T S) {s : Finset V} (hs : s∈T) :
 ext (D p) s = oneDelta (ext p) s := by
 classical
 by_cases hS : S⊆s
 · simp [ext,hs,hS,D]
 · have h : ¬ (s∈T ∧ S⊆s) := fun h=>hS h.2
   simp only [ext,dite_eq_right h]
   unfold oneDelta
   symm
   apply sum_eq_zero
   intro x hx
   by_cases h' : s.erase x∈T ∧ S⊆s.erase x
   · exact (hS (h'.2.trans (erase_subset _ _))).elim
   · simp [h',ext]

omit [Fintype V] in
theorem D_sq (hT : ClosedFaces T) (p : C T S) : D (D p) = 0 := by
 funext s
 change oneDelta (ext (D p)) s.val = 0
 unfold oneDelta
 have h : (∑ x∈s.val, ext (D p) (s.val.erase x)) =
     ∑ x∈s.val, oneDelta (ext p) (s.val.erase x) := by
   apply sum_congr rfl
   intro x hx
   exact ext_D_on p (hT _ s.property.1 _ (erase_subset _ _))
 rw [h]
 exact doubleErase_sum_zero s.val (ext p)

/-- The trace over the facets of cochains on the faces of `T` containing `S`. -/
def Tr (d : ℕ) : C T S →ₗ[F] F where
 toFun p := oneTrace T d (ext p)
 map_add' p q := by simp only [oneTrace,ext_add,sum_add_distrib]
 map_smul' a p := by simp only [oneTrace,ext_smul,Finset.mul_sum,smul_eq_mul,RingHom.id_apply]

/-- The part of a cochain on the faces with `k + 1` vertices. -/
def grade (k : ℕ) (p : C T S) : C T S := fun s =>
 if s.val.card=k+1 then p s else 0

omit [Fintype V] in
theorem grade_on (k : ℕ) (p : C T S) : OneDegree T k (ext (grade k p)) := by
 intro s hs hcard
 classical
 by_cases h : s∈T ∧ S⊆s
 <;> simp [ext,h,grade,hcard]

omit [Fintype V] in
theorem grade_D (k : ℕ) (p : C T S) : D (grade k p) = grade (k+1) (D p) := by
 classical
 funext s
 by_cases hs : s.val.card=k+2
 · have he : s.val.card=k+1+1 := by omega
   change oneDelta (ext (grade k p)) s.val = if s.val.card=k+1+1 then D p s else 0
   rw [ite_eq_left he]
   change (∑ x∈s.val, ext (grade k p) (s.val.erase x)) = ∑ x∈s.val, ext p (s.val.erase x)
   apply sum_congr rfl
   intro x hx
   by_cases h : s.val.erase x ∈ T ∧ S⊆s.val.erase x
   · have hc : (s.val.erase x).card=k+1 := by rw [card_erase_of_mem hx,hs]; omega
     simp [ext,h,grade,hc]
   · simp [ext,h]
 · have he : s.val.card≠k+1+1 := by omega
   change oneDelta (ext (grade k p)) s.val = if s.val.card=k+1+1 then D p s else 0
   rw [ite_eq_right he]
   change (∑ x∈s.val, ext (grade k p) (s.val.erase x)) = 0
   apply sum_eq_zero
   intro x hx
   by_cases h : s.val.erase x∈T ∧ S⊆s.val.erase x
   · have hc : (s.val.erase x).card≠k+1 := by
         rw [card_erase_of_mem hx]; have hh := card_pos.mpr ⟨x,hx⟩; omega
     simp [ext,h,grade,hc]
   · simp [ext,h]

omit [Fintype V] [DecidableEq V] in
theorem grade_zero (k : ℕ) : grade (T:=T) (S:=S) k 0 = 0 := by
 funext s
 simp [grade]

omit [Fintype V] in
theorem grade_closed (k : ℕ) (p : C T S) (hp : D p=0) : OneClosed T (ext (grade k p)) := by
 intro s hs
 rw [← ext_D_on _ hs,grade_D,hp,grade_zero]
 simp [ext]

theorem Tr_grade (d : ℕ) (p : C T S) : Tr d (grade d p)=Tr d p := by
 classical
 change oneTrace T d (ext (grade d p))=oneTrace T d (ext p)
 unfold oneTrace
 apply sum_congr rfl
 intro s hs
 have hc := (mem_filter.mp hs).2.2
 by_cases h : s∈T ∧ S⊆s <;> simp [ext,h,grade,hc]

omit [Fintype V] [DecidableEq V] in
theorem grade_sum {d : ℕ} (hS : S.Nonempty) (hb : FaceBound T d) (p : C T S) :
 (∑ k ∈ range (d+1), grade k p)=p := by
 classical
 funext s
 simp only [Finset.sum_apply]
 have hp : 0<s.val.card := card_pos.mpr (hS.mono s.property.2)
 have hb' := hb _ s.property.1
 let k := s.val.card-1
 have hk : k∈range (d+1) := by simp [k]; omega
 rw [Finset.sum_eq_single k]
 · change (if s.val.card=k+1 then p s else 0)=p s
   rw [ite_eq_left (show s.val.card=k+1 by dsimp [k]; omega)]
 · intro j hj hjk
   have h : s.val.card≠j+1 := by intro h; apply hjk; dsimp [k]; omega
   simp [grade,h]
 · exact fun h => (h hk).elim

theorem global_exact (T : Set (Finset V)) (d : ℕ) (hT : ClosedFaces T)
 (hb : FaceBound T d) (hL : LocalCohomology T d) {S : Finset V} (hS : S.Nonempty)
 (p : C T S) (hp : D p=0) (htr : Tr d p=0) :
 ∃g : C T S, D g=p := by
 classical
 have hfill (k : ℕ) (hk : k∈range (d+1)) : ∃ g : C T S, D g=grade k p := by
  have hkd : k≤d := Nat.le_of_lt_succ (mem_range.mp hk)
  have htrace : k<d ∨ oneTrace T d (ext (grade k p))=0 := by
   by_cases h : k=d
   · subst k; right
     change Tr d (grade d p)=0
     rw [Tr_grade,htr]
   · exact Or.inl (by omega)
  have h := hL S hS k hkd (ext (grade k p)) (ext_support _) (grade_on _ _) (grade_closed _ _ hp)
      htrace
  by_cases hz : k=0
  · rw [ite_eq_left hz] at h
    use 0
    rw [map_zero]
    funext s
    exact ((ext_active _ s).symm.trans (h _ s.property.1)).symm
  · rw [ite_eq_right hz] at h
    obtain ⟨g,hgs,hgd,hδ⟩ := h
    let g' : C T S := fun s => g s.val
    use g'
    funext s
    have hext : ∀ v∈T, ext g' v=g v := by
      intro v hv
      by_cases hvs : S⊆v
      · simp [ext,hv,hvs,g']
      · simp [ext,hvs,hgs _ hvs]
    change (∑ x∈s.val, ext g' (s.val.erase x)) = grade k p s
    have hD : (∑ x∈s.val, ext g' (s.val.erase x))=oneDelta g s.val := by
      unfold oneDelta
      apply sum_congr rfl
      intro x hx
      exact hext _ (hT _ s.property.1 _ (erase_subset _ _))
    rw [hD,hδ _ s.property.1,ext_active]
 let g : ℕ → C T S := fun k => if hk : k∈range (d+1) then Classical.choose (hfill k hk) else 0
 use ∑ k∈range (d+1),g k
 rw [map_sum]
 have hsum : (∑ k∈range (d+1),D (g k))=∑ k∈range (d+1), grade k p := by
  apply sum_congr rfl
  intro k hk
  simp only [g,dite_eq_left hk]
  exact Classical.choose_spec (hfill k hk)
 rw [hsum,grade_sum hS hb]

end LocalProduct
end TopComb.BorelDiagonal

noncomputable section
open Finset
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal.LocalProduct

/-- Char-two cancellation in any module. -/
theorem add_self_F {M : Type*} [AddCommGroup M] [Module F M] (x : M) : x+x=0 := by
 rw [← two_smul F x]
 rw [show (2 : F)=0 by decide,zero_smul]

/-- A square-zero linear differential with only its top trace as
cohomology admits a contraction to a chosen trace-one cocycle.
No finite-dimensional splitting is assumed; it is constructed. -/
theorem linear_contraction {M : Type*} [AddCommGroup M] [Module F M]
 (D : M →ₗ[F] M) (tr : M →ₗ[F] F) (u : M)
 (hD : ∀ x, D (D x)=0) (htr : ∀ x, tr (D x)=0)
 (huD : D u=0) (hut : tr u=1)
 (hex : ∀ x, D x=0 → tr x=0 → ∃y, D y=x) :
 ∃ H : M →ₗ[F] M, ∀ x, D (H x)+H (D x)=x+tr x • u := by
 classical
 let P : M →ₗ[F] M := tr.smulRight u
 have hPD (x : M) : D (P x)=0 := by
  change D (tr x • u)=0
  rw [map_smul,huD,smul_zero]
 have hPt (x : M) : tr (P x)=tr x := by
  change tr (tr x • u)=tr x
  rw [map_smul,hut,smul_eq_mul,mul_one]
 have hDP (x : M) : P (D x)=0 := by
  change tr (D x) • u=0
  rw [htr,zero_smul]
 have hsur : D.rangeRestrict.range=⊤ := LinearMap.range_eq_top.mpr (by
  intro z
  obtain ⟨x,hx⟩ := LinearMap.mem_range.mp z.property
  exact ⟨x,Subtype.ext hx⟩)
 obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective D.rangeRestrict hsur
 have hsr (z : D.range) : D (s z)=z.val := by
  exact congrArg Subtype.val (LinearMap.congr_fun hs z)
 let s' : D.range →ₗ[F] M := s + P.comp s
 have hsr' (z : D.range) : D (s' z)=z.val := by
  change D (s z+P (s z))=z.val
  rw [map_add,hsr,hPD,add_zero]
 have hst (z : D.range) : tr (s' z)=0 := by
  change tr (s z+P (s z))=0
  rw [map_add,hPt,sum_self_zmod2]
 let K : M →ₗ[F] M := LinearMap.id + s'.comp D.rangeRestrict + P
 have hK (x : M) : K x∈D.range := by
  apply LinearMap.mem_range.mpr
  apply hex
  · change D (x+s' (D.rangeRestrict x)+P x)=0
    rw [map_add,map_add,hsr',hPD,add_zero]
    change D x+D x=0
    exact add_self_F _
  · change tr (x+s' (D.rangeRestrict x)+P x)=0
    rw [map_add,map_add,hst,hPt,add_zero,sum_self_zmod2]
 let H := s'.comp (K.codRestrict D.range hK)
 use H
 intro x
 have hKa : D (H x)=K x := hsr' _
 have hKD : K (D x)=D x := by
  change D x+s' (D.rangeRestrict (D x))+P (D x)=D x
  have hz : D.rangeRestrict (D x)=0 := Subtype.ext (hD x)
  rw [hz,map_zero,hDP,add_zero,add_zero]
 have hHD : H (D x)=s' (D.rangeRestrict x) := by
  change s' ((K.codRestrict D.range hK) (D x))=s' (D.rangeRestrict x)
  congr 1
  exact Subtype.ext hKD
 rw [hKa,hHD]
 change (x+s' (D.rangeRestrict x)+P x)+s' (D.rangeRestrict x)=x+P x
 rw [show (x+s' (D.rangeRestrict x)+P x)+s' (D.rangeRestrict x)=
     x+P x+(s' (D.rangeRestrict x)+s' (D.rangeRestrict x)) by abel]
 rw [add_self_F,add_zero]

end TopComb.BorelDiagonal.LocalProduct

noncomputable section
open Finset
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal.LocalProduct

section Tensor
variable {I : Type*} [Fintype I]
/-- Linear endomorphisms of the functions on a finite type. -/
abbrev LMap (I : Type*) := (I→F) →ₗ[F] (I→F)
/-- Functions of two variables on a finite type. -/
abbrev Bi (I : Type*) := I→I→F

/-- A linear map acting on the first variable. -/
def leftAct (L : LMap I) (f : Bi I) : Bi I := fun i j => L (fun x=>f x j) i
/-- A linear map acting on the second variable. -/
def rightAct (L : LMap I) (f : Bi I) : Bi I := fun i j => L (f i) j

omit [Fintype I] in
theorem leftAct_add (L : LMap I) (f g : Bi I) :
 leftAct L (f+g)=leftAct L f+leftAct L g := by
 funext i j
 change L ((fun x=>f x j)+(fun x=>g x j)) i = (L (fun x=>f x j)+L (fun x=>g x j)) i
 rw [map_add]

omit [Fintype I] in
theorem rightAct_add (L : LMap I) (f g : Bi I) :
 rightAct L (f+g)=rightAct L f+rightAct L g := by
 funext i j
 change L (f i+g i) j=(L (f i)+L (g i)) j
 rw [map_add]

omit [Fintype I] in
theorem leftAct_zero (L : LMap I) : leftAct L 0=0 := by
 funext i j
 change L 0 i=0
 rw [map_zero]
 rfl

omit [Fintype I] in
theorem rightAct_zero (L : LMap I) : rightAct L 0=0 := by
 funext i j
 change L 0 j=0
 rw [map_zero]
 rfl

/-- Expansion in the finite coordinate basis, valid for every
linear map. This proves that operators on different factors commute
without requiring any choice of special bases or tensor APIs. -/
theorem linear_expand (L : LMap I) (f : I→F) (i : I) :
 L f i = ∑ j : I, f j * L (Pi.single j (1:F)) i := by
 classical
 have h : f=∑ j : I, f j • Pi.single j (1:F) := by
  funext k
  rw [Finset.sum_apply,Finset.sum_eq_single k]
  · simp [smul_eq_mul]
  · intro b hb hbk
    simp [Ne.symm hbk]
  · simp
 calc
  _ = L (∑ j : I, f j • Pi.single j (1:F)) i := congrArg (fun x=>L x i) h
  _ = _ := by simp [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem left_right_commute (L R : LMap I) (f : Bi I) :
 leftAct L (rightAct R f)=rightAct R (leftAct L f) := by
 classical
 funext i j
 change L (fun x=>R (f x) j) i = R (fun y=>L (fun x=>f x y) i) j
 rw [linear_expand L (fun x=>R (f x) j),linear_expand R (fun y=>L (fun x=>f x y) i)]
 calc
  _ = ∑ x : I, ∑ y : I, (f x y * R (Pi.single y (1:F)) j) * L (Pi.single x (1:F)) i := by
    apply sum_congr rfl
    intro x hx
    rw [linear_expand R (f x),Finset.sum_mul]
  _ = ∑ y : I, ∑ x : I, (f x y * L (Pi.single x (1:F)) i) * R (Pi.single y (1:F)) j := by
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro y hy
    apply sum_congr rfl
    intro x hx
    ring
  _ = _ := by
    apply sum_congr rfl
    intro y hy
    rw [linear_expand L (fun x=>f x y),Finset.sum_mul]

omit [Fintype I] in
theorem contract_left (D H P : LMap I) (h : ∀ x, D (H x)+H (D x)=x+P x) (f : Bi I) :
 leftAct D (leftAct H f)+leftAct H (leftAct D f)=f+leftAct P f := by
 funext i j
 exact congrFun (h (fun x=>f x j)) i

omit [Fintype I] in
theorem contract_right (D H P : LMap I) (h : ∀ x, D (H x)+H (D x)=x+P x) (f : Bi I) :
 rightAct D (rightAct H f)+rightAct H (rightAct D f)=f+rightAct P f := by
 funext i j
 exact congrFun (h (f i)) j

omit [Fintype I] in
theorem leftAct_comp_zero (D P : LMap I) (h : ∀ x, D (P x)=0) (f : Bi I) :
 leftAct D (leftAct P f)=0 := by
 funext i j
 exact congrFun (h (fun x=>f x j)) i

/-- The tensor product differential: the sum of the actions on both variables. -/
def biDelta (D : LMap I) (f : Bi I) : Bi I := leftAct D f+rightAct D f

omit [Fintype I] in
theorem biDelta_add (D : LMap I) (f g : Bi I) :
 biDelta D (f+g)=biDelta D f+biDelta D g := by
 unfold biDelta
 rw [leftAct_add,rightAct_add]
 abel

/-- Tensor product contraction. The cross-factor cancellation is
proved explicitly, including the two top projections. -/
theorem tensor_exact (D trH P : LMap I) (tr : (I→F)→ₗ[F]F) (u : I→F)
 (hH : ∀ x, D (trH x)+trH (D x)=x+P x)
 (hPD : ∀ x, P (D x)=0) (hDP : ∀ x, D (P x)=0)
 (hP : ∀ x, P x=tr x • u)
 (f : Bi I) (hf : biDelta D f=0)
 (ht : tr (fun x=>tr (f x))=0) :
 ∃ g : Bi I, biDelta D g=f := by
 classical
 have hLR : leftAct D f=rightAct D f := by
  have z := congrArg (fun w : Bi I => w+rightAct D f) hf
  change (leftAct D f+rightAct D f)+rightAct D f=0+rightAct D f at z
  rw [add_assoc,add_self_F,add_zero,zero_add] at z
  exact z
 have h1 : biDelta D (leftAct trH f)=f+leftAct P f := by
  unfold biDelta
  rw [← left_right_commute trH D f,← hLR,contract_left D trH P hH]
 have hzero : leftAct P (rightAct trH (rightAct D f))=0 := by
  rw [left_right_commute P trH,← hLR,leftAct_comp_zero P D hPD,rightAct_zero]
 have h2 : biDelta D (leftAct P (rightAct trH f))=leftAct P f+leftAct P (rightAct P f) := by
  unfold biDelta
  rw [leftAct_comp_zero D P hDP,zero_add,← left_right_commute P D]
  have h := congrArg (leftAct P) (contract_right D trH P hH f)
  rw [leftAct_add,leftAct_add,hzero,add_zero] at h
  exact h
 have hPP : leftAct P (rightAct P f)=0 := by
  funext i j
  change P (fun x=>P (f x) j) i=0
  simp only [hP,Pi.smul_apply,smul_eq_mul]
  have hh : (fun x => tr (f x) * u j)=u j • (fun x=>tr (f x)) := by
    funext x
    simp [smul_eq_mul,mul_comm]
  rw [hh,map_smul,ht,smul_zero,zero_mul]
 use leftAct trH f+leftAct P (rightAct trH f)
 rw [biDelta_add,h1,h2,hPP,add_zero,add_assoc,add_self_F,add_zero]

end Tensor
end TopComb.BorelDiagonal.LocalProduct

noncomputable section
open Finset
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal.LocalProduct
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {T : Set (Finset V)} {S : Finset V}

theorem Tr_D_zero (d : ℕ) (he : EvenRidges T d) (p : C T S) :
 Tr d (D p)=0 := by
 change oneTrace T d (ext (D p))=0
 rw [← oneTrace_delta_zero T d he (ext p)]
 unfold oneTrace
 apply sum_congr rfl
 intro s hs
 exact ext_D_on p (mem_filter.mp hs).2.1

/-- A single facet gives the unit-trace representative in ordinary top degree. -/
theorem unit_trace (d : ℕ) (hb : FaceBound T d) (τ : Finset V)
 (hτ : τ∈T) (hsτ : S⊆τ) (hc : τ.card=d+1) :
 ∃ u : C T S, D u=0 ∧ Tr d u=1 := by
 classical
 let u : C T S := fun s => if s.val=τ then 1 else 0
 use u
 have hg : grade d u=u := by
  funext s
  by_cases h : s.val=τ
  · simp [grade,u,h,hc]
  · simp [grade,u,h]
 refine ⟨?_,?_⟩
 · rw [← hg,grade_D]
   funext s
   have h : s.val.card≠d+1+1 := by have h' := hb _ s.property.1; omega
   simp [grade,h]
 · change oneTrace T d (ext u)=1
   unfold oneTrace
   rw [Finset.sum_eq_single τ]
   · simp [ext,hτ,hsτ,u]
   · intro s hs hst
     by_cases h : s∈T ∧ S⊆s <;> simp [ext,h,u,hst]
   · intro h
     exact (h (by simp [hτ,hc])).elim

/-- Extend a function on the supported product to all vertex sets. -/
def extBi (f : Bi (Active T S)) (s t : Finset V) : F :=
 if hs : s∈T ∧ S⊆s then if ht : t∈T ∧ S⊆t then f ⟨s,hs⟩ ⟨t,ht⟩ else 0 else 0

omit [Fintype V] in
theorem extBi_support (f : Bi (Active T S)) : CommonSupport S (extBi f) := by
 intro s t h
 classical
 by_cases hs : s∈T ∧ S⊆s
 · have ht : ¬ (t∈T ∧ S⊆t) := fun h' => h ⟨hs.2,h'.2⟩
   simp [extBi,hs,ht]
 · simp [extBi,hs]

omit [Fintype V] in
theorem extBi_active (f : Bi (Active T S)) (s t : Active T S) :
 extBi f s.val t.val=f s t := by rw [extBi,dite_eq_left s.property,dite_eq_left t.property]

omit [Fintype V] in
theorem extBi_restrict (f : Cochain V) (hf : CommonSupport S f) :
 EqOnFaces T (extBi (fun a b : Active T S => f a.val b.val)) f := by
 classical
 intro s hs t ht
 by_cases hss : S⊆s <;> by_cases hst : S⊆t
 · simp [extBi,hs,ht,hss,hst]
 · simp [extBi,hs,ht,hss,hst,hf s t (by simp [hst])]
 · simp [extBi,hss,hf s t (by simp [hss])]
 · simp [extBi,hss,hf s t (by simp [hss])]

omit [Fintype V] in
theorem extBi_delta_active (f : Bi (Active T S)) (s t : Active T S) :
 delta (extBi f) s.val t.val=biDelta D f s t := by
 classical
 unfold delta biDelta leftAct rightAct
 change (∑ x∈s.val, extBi f (s.val.erase x) t.val) +
     (∑ y∈t.val, extBi f s.val (t.val.erase y)) =
     oneDelta (ext (fun x=>f x t)) s.val + oneDelta (ext (f s)) t.val
 unfold oneDelta
 congr 1
 · apply sum_congr rfl
   intro x hx
   by_cases h : s.val.erase x∈T ∧ S⊆s.val.erase x <;> simp [extBi,ext,h,t.property]
 · apply sum_congr rfl
   intro y hy
   by_cases h : t.val.erase y∈T ∧ S⊆t.val.erase y <;> simp [extBi,ext,h,s.property]

omit [Fintype V] in
theorem delta_support {f : Cochain V} (hf : CommonSupport S f) :
 CommonSupport S (delta f) := by
 intro s t h
 unfold delta
 rw [sum_eq_zero,sum_eq_zero,add_zero]
 · intro y hy
   exact hf _ _ (fun h'=>h ⟨h'.1,h'.2.trans (erase_subset _ _)⟩)
 · intro x hx
   exact hf _ _ (fun h'=>h ⟨h'.1.trans (erase_subset _ _),h'.2⟩)

theorem topTrace_extBi (f : Bi (Active T S)) (d : ℕ) :
 topTrace T d (extBi f) = Tr d (fun s => Tr d (f s)) := by
 classical
 unfold topTrace
 change (∑ s∈univ.powerset.filter (fun s=>s∈T∧s.card=d+1),
       ∑ t∈univ.powerset.filter (fun t=>t∈T∧t.card=d+1), extBi f s t)=
       oneTrace T d (ext (fun s=>Tr d (f s)))
 unfold oneTrace
 apply sum_congr rfl
 intro s hs
 by_cases h : s∈T ∧ S⊆s
 · rw [ext,dite_eq_left h]
   change _=oneTrace T d (ext (f ⟨s,h⟩))
   unfold oneTrace
   apply sum_congr rfl
   intro t ht
   simp only [extBi,ext,dite_eq_left h]
 · simp [extBi,ext,h]

omit [DecidableEq V] in
theorem topTrace_congr {f g : Cochain V} (h : EqOnFaces T f g) (d : ℕ) :
 topTrace T d f=topTrace T d g := by
 unfold topTrace
 apply sum_congr rfl
 intro s hs
 apply sum_congr rfl
 intro t ht
 exact h s (mem_filter.mp hs).2.1 t (mem_filter.mp ht).2.1

omit [DecidableEq V] in
theorem topTrace_lt {f : Cochain V} (q d : ℕ) (hf : DegreeOn T q f) (hq : q<2*d) :
 topTrace T d f=0 := by
 unfold topTrace
 apply sum_eq_zero
 intro s hs
 apply sum_eq_zero
 intro t ht
 apply hf s (mem_filter.mp hs).2.1 t (mem_filter.mp ht).2.1
 have h1 := (mem_filter.mp hs).2.2
 have h2 := (mem_filter.mp ht).2.2
 omega

omit [Fintype V] in
/-- Projection of a primitive onto the required total cochain degree. -/
theorem primitive_degree {f g : Cochain V} (q : ℕ) (hq : 0<q)
 (hf : DegreeOn T q f) (hgS : CommonSupport S g) (hδ : EqOnFaces T (delta g) f) :
 ∃ h : Cochain V, CommonSupport S h ∧ DegreeOn T (q-1) h ∧ EqOnFaces T (delta h) f := by
 classical
 let h : Cochain V := fun s t => if s.card+t.card=q+1 then g s t else 0
 refine ⟨h,?_,?_,?_⟩
 · intro s t hs
   simp [h,hgS _ _ hs]
 · intro s hs t ht hq'
   have hne : s.card+t.card≠q+1 := by omega
   simp [h,hne]
 · intro s hs t ht
   by_cases he : s.card+t.card=q+2
   · have hsame : delta h s t=delta g s t := by
      unfold delta
      congr 1
      · apply sum_congr rfl
        intro x hx
        have hc : (s.erase x).card+t.card=q+1 := by
            rw [card_erase_of_mem hx]; have hp := card_pos.mpr ⟨x,hx⟩; omega
        simp [h,hc]
      · apply sum_congr rfl
        intro y hy
        have hc : s.card+(t.erase y).card=q+1 := by
            rw [card_erase_of_mem hy]; have hp := card_pos.mpr ⟨y,hy⟩; omega
        simp [h,hc]
     rw [hsame,hδ s hs t ht]
   · rw [hf s hs t ht he]
     unfold delta
     rw [sum_eq_zero,sum_eq_zero,add_zero]
     · intro y hy
       have hc : s.card+(t.erase y).card≠q+1 := by
           rw [card_erase_of_mem hy]; have hp := card_pos.mpr ⟨y,hy⟩; omega
       simp [h,hc]
     · intro x hx
       have hc : (s.erase x).card+t.card≠q+1 := by
           rw [card_erase_of_mem hx]; have hp := card_pos.mpr ⟨x,hx⟩; omega
       simp [h,hc]

/-- The supported product exactness follows from the single-factor shifted
link cochain exactness and facet purity. In particular ColumnExact is no
longer an assumption. -/
theorem columnExact_of_localCohomology (T : Set (Finset V)) (d : ℕ)
 (hT : ClosedFaces T) (hb : FaceBound T d) (he : EvenRidges T d)
 (hL : LocalCohomology T d)
 (hPure : ∀ S∈T, S.Nonempty → ∃ τ∈T, S⊆τ ∧ τ.card=d+1) :
 ColumnExact T d := by
 classical
 intro S hS q hq hqd f hfS hfD hfC htrace
 by_cases hST : S∈T
 · obtain ⟨τ,hτ,hsτ,hc⟩ := hPure S hST hS
   obtain ⟨u,huD,hut⟩ := unit_trace d hb τ hτ hsτ hc
   obtain ⟨H,hH⟩ := linear_contraction (D : C T S→ₗ[F] C T S) (Tr d : C T S→ₗ[F] F) u
       (D_sq hT) (Tr_D_zero d he) huD hut (global_exact T d hT hb hL hS)
   let P : C T S→ₗ[F] C T S := (Tr d).smulRight u
   let f' : Bi (Active T S) := fun a b=>f a.val b.val
   have hf' : EqOnFaces T (extBi f') f := extBi_restrict f hfS
   have hclosed : biDelta D f'=0 := by
     funext s t
     rw [← extBi_delta_active]
     exact (delta_eqOnFaces hT hf' s.val s.property.1 t.val t.property.1).trans
       (hfC s.val s.property.1 t.val t.property.1)
   have htrace' : Tr d (fun s=>Tr d (f' s))=0 := by
     rw [← topTrace_extBi,topTrace_congr hf']
     exact htrace.elim (topTrace_lt q d hfD) id
   have hpD (x : C T S) : P (D x)=0 := by
     change Tr d (D x) • u=0
     rw [Tr_D_zero d he,zero_smul]
   have hDp (x : C T S) : D (P x)=0 := by
     change D (Tr d x • u)=0
     rw [map_smul,huD,smul_zero]
   obtain ⟨g,hg⟩ := tensor_exact D H P (Tr d) u hH hpD hDp (fun _=>rfl) f' hclosed htrace'
   have hgS := extBi_support g
   have hδ : EqOnFaces T (delta (extBi g)) f := by
     intro s hs t ht
     by_cases hss : S⊆s <;> by_cases hts : S⊆t
     · let a : Active T S := ⟨s,hs,hss⟩
       let b : Active T S := ⟨t,ht,hts⟩
       have h' := congrFun (congrFun hg a) b
       rw [← extBi_delta_active] at h'
       exact h'
     · exact (delta_support hgS s t (by simp [hts])).trans (hfS s t (by simp [hts])).symm
     · exact (delta_support hgS s t (by simp [hss])).trans (hfS s t (by simp [hss])).symm
     · exact (delta_support hgS s t (by simp [hss])).trans (hfS s t (by simp [hss])).symm
   exact primitive_degree q hq hfD hgS hδ
 · refine ⟨0,?_,?_,?_⟩
   · intro s t h; rfl
   · intro s hs t ht hd; rfl
   · rw [delta_zero]
     intro s hs t ht
     exact (hfS s t (fun h=>hST (hT _ hs _ h.1))).symm

end TopComb.BorelDiagonal.LocalProduct

noncomputable section
open Finset
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal.LocalProduct

variable {W : Type*} [DecidableEq W] [Fintype W]

theorem columnExact_of_localHomology (T : Set (Finset W)) (d : ℕ)
 (hT : ClosedFaces T) (hb : FaceBound T d) (he : EvenRidges T d)
 (hL : LocalHomology T d)
 (hPure : ∀ S∈T, S.Nonempty → ∃ τ∈T, S⊆τ ∧ τ.card=d+1) :
 ColumnExact T d :=
 columnExact_of_localCohomology T d hT hb he (localCohomology_of_homology T d hT hL) hPure

/-- Actual finite chain-map nonexistence under shifted local link homology
and the mod-two fundamental cycle/facet hypotheses, without product
cochain exactness or diagonal/cohomology-class hypotheses. -/
theorem no_full_simplex_of_localHomology {V : Type*} [DecidableEq V]
 {a : Chains V →ₗ[F] Chains W} {T : Set (Finset W)} {d : ℕ} (hd : 0<d)
 (hT : ClosedFaces T) (hb : FaceBound T d) (hEven : EvenRidges T d)
 (hL : LocalHomology T d)
 (hPure : ∀ S∈T, S.Nonempty → ∃ τ∈T, S⊆τ ∧ τ.card=d+1)
 (ha : IsChainMap a) (hs : SupportedMap a T) (hdis : AlmostDisjoint a)
 (haug : AugmentedVertices a) (v a₀ : V) (B : Finset V)
 (hv : v ∉ B) (ha₀ : a₀ ∉ B) (hva : v ≠ a₀) (hcard : B.card=d) : False := by
 have hpure : PureVertices T d := by
  intro w hw
  obtain ⟨τ,hτ,hsub,hc⟩ := hPure {w} hw (singleton_nonempty _)
  exact ⟨τ,hτ,hsub (mem_singleton_self _),hc⟩
 exact no_full_simplex_of_columns hd hT hb hpure hEven
  (columnExact_of_localHomology T d hT hb hEven hL hPure) ha hs hdis haug v a₀ B hv ha₀ hva hcard

end TopComb.BorelDiagonal.LocalProduct
