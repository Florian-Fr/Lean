module

public import TopComb.Hedetniemi.Height.PathComparison
public import TopComb.WreathSquareSpectral.SquareClasses

/-!
# Squaring in double loop spaces through the diagonal

The double-loop multiplication is homotopy commutative by the interchange law, and squaring
factors through the diagonal (`doubleLoopSquare_eq_comp_diagonal`). Hence squaring annihilates
mod-two cohomology classes whose cup squares vanish
(`doubleLoopSquare_pull_zero_of_cup_squares`).
-/

@[expose] public section

set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 750000
noncomputable section
open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology Topology TopCat
open scoped unitInterval
namespace TopComb.Hedetniemi.Height
open TopComb.Height (H R F cup cross HomologyGroup dualEquiv pushHomology)
open TopComb.WreathSquareSpectral (swapPull exists_norm_of_odd exists_cross_self_add_norm)
open TopComb.Postnikov (pull pull_comp pull_id pull_homotopic)

variable {X : Type} [TopologicalSpace X]

/-- The ordinary diagonal continuous map. -/
def diagonalMap (X : Type) [TopologicalSpace X] : C(X,X×X) :=
 (ContinuousMap.id X).prodMk (ContinuousMap.id X)

theorem pull_diagonal_norm (n : ℕ) (a : H (X×X) n) :
 pull (diagonalMap X) R n (a+swapPull X n a)=0 := by
 have hswap : (ContinuousMap.prodSwap : C(X×X,X×X)).comp (diagonalMap X)=diagonalMap X := by
   ext x <;> rfl
 rw [map_add,show swapPull X n a=pull (.prodSwap : C(X×X,X×X)) R n a from rfl,
      ←pull_comp,hswap,←two_smul F _,show (2:F)=0 by decide,zero_smul]

theorem pull_diagonal_cross {p q n : ℕ} (h : p+q=n) (a : H X p) (b : H X q) :
 pull (diagonalMap X) R n (cross h a b)=cup h a b := by
 rw [cross,TopComb.Height.pull_cup,←pull_comp,←pull_comp]
 have h1 : (ContinuousMap.fst : C(X×X,X)).comp (diagonalMap X)=ContinuousMap.id X := by ext x; rfl
 have h2 : (ContinuousMap.snd : C(X×X,X)).comp (diagonalMap X)=ContinuousMap.id X := by ext x; rfl
 rw [h1,h2,pull_id,pull_id]

/-- Actual mod-two cohomological squaring of a homotopy commutative
multiplication: the Künneth bilinear-form description of invariant
classes supplies the off-diagonal norm, with no finite-type assumption. -/
theorem commutative_square_pull_zero (μ : C(X×X,X))
 (hcomm : (μ.comp (ContinuousMap.prodSwap : C(X×X,X×X))).Homotopic μ)
 (n : ℕ) (hn : 0<n)
 (hsq : ∀ p, 0<p → p+p=n → ∀ a : H X p, ∀ h : p+p=n, cup h a a=0)
 (a : H X n) :
 pull (μ.comp (diagonalMap X)) R n a=0 := by
 let u := pull μ R n a
 have hInv : swapPull X n u=u := by
   change pull (.prodSwap : C(X×X,X×X)) R n (pull μ R n a)=pull μ R n a
   rw [←pull_comp,pull_homotopic hcomm R n]
 rw [pull_comp]
 change pull (diagonalMap X) R n u=0
 by_cases hodd : Odd n
 · obtain ⟨m,hm⟩ := exists_norm_of_odd hodd hInv
   rw [hm,pull_diagonal_norm]
 · have heven : Even n := Nat.not_odd_iff_even.mp hodd
   obtain ⟨p,hp⟩ := heven
   obtain ⟨b,m,hm⟩ := exists_cross_self_add_norm hp.symm hInv
   rw [hm,map_add,pull_diagonal_cross,pull_diagonal_norm,add_zero]
   exact hsq p (by omega) hp.symm b hp.symm

/-- The induced mod-two singular homology map of a homotopy commutative multiplication composed
with the diagonal vanishes in all positive degrees whose midpoint cup squares vanish. -/
theorem commutative_square_push_zero (μ : C(X×X,X))
 (hcomm : (μ.comp (ContinuousMap.prodSwap : C(X×X,X×X))).Homotopic μ)
 (n : ℕ) (hn : 0<n)
 (hsq : ∀ p, 0<p → p+p=n → ∀ a : H X p, ∀ h : p+p=n, cup h a a=0) :
 pushHomology (μ.comp (diagonalMap X)) n=0 := by
 ext w
 apply (Module.forall_dual_apply_eq_zero_iff F _).1
 intro φ
 obtain ⟨a,rfl⟩ := (dualEquiv X n).surjective φ
 rw [←TopComb.Height.dualEquiv_pull,commutative_square_pull_zero μ hcomm n hn hsq,map_zero]
 rfl

/-- Composition with two maps on a common source. -/
def mulOn {Z : Type} [TopologicalSpace Z] (m : C(X×X,X)) (f g : C(Z,X)) :
 C(Z,X) := m.comp (f.prodMk g)

theorem mulOn_homotopic {Z : Type} [TopologicalSpace Z]
 (m : C(X×X,X)) {f f' g g' : C(Z,X)}
 (hf : f.Homotopic f') (hg : g.Homotopic g') :
 (mulOn m f g).Homotopic (mulOn m f' g') :=
 (ContinuousMap.Homotopic.refl m).comp (hf.prodMk hg)

theorem mulOn_interchange {Z : Type} [TopologicalSpace Z]
 (m o : C(X×X,X))
 (h : ∀ a b c d, m (o (a,b),o (c,d))=o (m (a,c),m (b,d)))
 (a b c d : C(Z,X)) :
 mulOn m (mulOn o a b) (mulOn o c d)=mulOn o (mulOn m a c) (mulOn m b d) := by
 ext x
 exact h (a x) (b x) (c x) (d x)

theorem mulOn_left_unit {Z : Type} [TopologicalSpace Z] (m : C(X×X,X)) (e : X)
 (h : (mulOn m (ContinuousMap.const X e) (ContinuousMap.id X)).Homotopic (ContinuousMap.id X))
 (f : C(Z,X)) : (mulOn m (ContinuousMap.const Z e) f).Homotopic f := by
 have hf := h.comp (ContinuousMap.Homotopic.refl f)
 have h1 : (mulOn m (ContinuousMap.const X e) (ContinuousMap.id X)).comp f =
      mulOn m (ContinuousMap.const Z e) f := by ext x; rfl
 have h2 : (ContinuousMap.id X).comp f=f := by ext x; rfl
 rwa [h1,h2] at hf

theorem mulOn_right_unit {Z : Type} [TopologicalSpace Z] (m : C(X×X,X)) (e : X)
 (h : (mulOn m (ContinuousMap.id X) (ContinuousMap.const X e)).Homotopic (ContinuousMap.id X))
 (f : C(Z,X)) : (mulOn m f (ContinuousMap.const Z e)).Homotopic f := by
 have hf := h.comp (ContinuousMap.Homotopic.refl f)
 have h1 : (mulOn m (ContinuousMap.id X) (ContinuousMap.const X e)).comp f =
      mulOn m f (ContinuousMap.const Z e) := by ext x; rfl
 have h2 : (ContinuousMap.id X).comp f=f := by ext x; rfl
 rwa [h1,h2] at hf

/-- Homotopy Eckmann–Hilton with strict interchange and homotopy units.
This is an actual continuous-map homotopy, not merely a statement on
homotopy groups. -/
theorem interchange_homotopy_commutative
 (m o : C(X×X,X)) (e : X)
 (hml : (mulOn m (ContinuousMap.const X e) (ContinuousMap.id X)).Homotopic (ContinuousMap.id X))
 (hmr : (mulOn m (ContinuousMap.id X) (ContinuousMap.const X e)).Homotopic (ContinuousMap.id X))
 (hol : (mulOn o (ContinuousMap.const X e) (ContinuousMap.id X)).Homotopic (ContinuousMap.id X))
 (hor : (mulOn o (ContinuousMap.id X) (ContinuousMap.const X e)).Homotopic (ContinuousMap.id X))
 (hint : ∀ a b c d, m (o (a,b),o (c,d))=o (m (a,c),m (b,d))) :
 (m.comp (ContinuousMap.prodSwap : C(X×X,X×X))).Homotopic m := by
 let a : C(X×X,X) := ContinuousMap.fst
 let b : C(X×X,X) := ContinuousMap.snd
 let c : C(X×X,X) := ContinuousMap.const _ e
 have h1 (f g : C(X×X,X)) : (mulOn m f g).Homotopic (mulOn o f g) := by
   have h := mulOn_homotopic m (mulOn_right_unit o e hor f).symm (mulOn_left_unit o e hol g).symm
   change (mulOn m f g).Homotopic (mulOn m (mulOn o f c) (mulOn o c g)) at h
   rw [mulOn_interchange m o hint] at h
   exact h.trans (mulOn_homotopic o (mulOn_right_unit m e hmr f) (mulOn_left_unit m e hml g))
 have h2 : (mulOn m b a).Homotopic (mulOn o a b) := by
   have h := mulOn_homotopic m (mulOn_left_unit o e hol b).symm (mulOn_right_unit o e hor a).symm
   change (mulOn m b a).Homotopic (mulOn m (mulOn o c b) (mulOn o a c)) at h
   rw [mulOn_interchange m o hint] at h
   exact h.trans (mulOn_homotopic o (mulOn_left_unit m e hml a) (mulOn_right_unit m e hmr b))
 have he : mulOn m b a=m.comp (ContinuousMap.prodSwap : C(X×X,X×X)) := by ext x; rfl
 have he' : mulOn m a b=m := by ext x; rfl
 rw [←he,←he']
 exact h2.trans (h1 a b).symm

end TopComb.Hedetniemi.Height

namespace TopComb.Hedetniemi.Height
open TopComb.Height (H R F cup cross HomologyGroup dualEquiv pushHomology)
open TopComb.Postnikov (pull)
open Set Topology Metric TauCeti
open scoped unitInterval

/-- Concatenation in the outer path coordinate. -/
def doubleLoopOuterMul (k : ℕ) : C(DoubleLoop k × DoubleLoop k,DoubleLoop k) :=
 ⟨fun p=>p.1.trans p.2,Path.continuous_trans⟩

theorem doubleLoopOuterMul_apply (k : ℕ) (a b : DoubleLoop k) :
 doubleLoopOuterMul k (a,b)=a.trans b := rfl

theorem doubleLoopOuter_right_unit (k : ℕ) :
 (mulOn (doubleLoopOuterMul k) (ContinuousMap.id (DoubleLoop k))
   (ContinuousMap.const (DoubleLoop k) (Path.refl _))).Homotopic
      (ContinuousMap.id (DoubleLoop k)) := by
 let f : I → I := fun t=>⟨Path.Homotopy.transReflReparamAux
     t,Path.Homotopy.transReflReparamAux_mem_I t⟩
 have hf : Continuous f := by fun_prop
 have h0 : f 0=0 := Subtype.ext Path.Homotopy.transReflReparamAux_zero
 have h1 : f 1=1 := Subtype.ext Path.Homotopy.transReflReparamAux_one
 refine ⟨(Path.reparamHomotopy (X:=InnerLoop k) f hf h0 h1).symm.cast ?_ rfl⟩
 exact ContinuousMap.ext fun γ=> (Path.Homotopy.trans_refl_reparam γ).symm

theorem doubleLoopOuter_left_unit (k : ℕ) :
 (mulOn (doubleLoopOuterMul k) (ContinuousMap.const (DoubleLoop k) (Path.refl _))
   (ContinuousMap.id (DoubleLoop k))).Homotopic
      (ContinuousMap.id (DoubleLoop k)) := by
 let f : I → I := fun t=>Set.projIcc 0 1 zero_le_one (2*(t:ℝ)-1)
 have hf : Continuous f := by fun_prop
 have h0 : f 0=0 := Subtype.ext (by norm_num [f])
 have h1 : f 1=1 := Subtype.ext (by norm_num [f])
 refine ⟨(Path.reparamHomotopy (X:=InnerLoop k) f hf h0 h1).symm.cast ?_ rfl⟩
 exact ContinuousMap.ext fun γ=> (Path.refl_trans_eq_reparam γ).symm

/-- Strict interchange of the two concatenation operations. -/
theorem doubleLoop_interchange (k : ℕ) (a b c d : DoubleLoop k) :
 doubleLoopMul k (doubleLoopOuterMul k (a,b),doubleLoopOuterMul k (c,d)) =
 doubleLoopOuterMul k (doubleLoopMul k (a,c),doubleLoopMul k (b,d)) := by
 apply Path.ext
 funext t
 rw [doubleLoopMul_apply,doubleLoopOuterMul_apply,doubleLoopOuterMul_apply,doubleLoopOuterMul_apply]
 rw [Path.trans_apply,Path.trans_apply,Path.trans_apply]
 split_ifs with h
 · rw [doubleLoopMul_apply]
 · rw [doubleLoopMul_apply]

/-- Native double-loop multiplication is homotopy commutative as a
continuous map, by the homotopy Eckmann–Hilton argument. -/
theorem doubleLoopMul_homotopy_commutative (k : ℕ) :
 ((doubleLoopMul k).comp
     (ContinuousMap.prodSwap : C(DoubleLoop k×DoubleLoop k,DoubleLoop k×DoubleLoop k))).Homotopic
    (doubleLoopMul k) := by
 apply interchange_homotopy_commutative (doubleLoopMul k) (doubleLoopOuterMul k) (Path.refl _)
 · exact doubleLoopMul_left_unit k
 · exact doubleLoopMul_right_unit k
 · exact doubleLoopOuter_left_unit k
 · exact doubleLoopOuter_right_unit k
 · exact doubleLoop_interchange k

theorem doubleLoopSquare_eq_comp_diagonal (k : ℕ) :
 doubleLoopSquare k=(doubleLoopMul k).comp (diagonalMap (DoubleLoop k)) :=
 ContinuousMap.ext (doubleLoopSquare_eq_mul_diag k)

/-- The squaring map on native double loops vanishes in degree n once
the midpoint cup squares vanish. -/
theorem doubleLoopSquare_pull_zero_of_cup_squares (k n : ℕ) (hn : 0<n)
 (hsq : ∀ p, 0<p → p+p=n → ∀ a : H (DoubleLoop k) p, ∀ h : p+p=n, cup h a a=0)
 (a : H (DoubleLoop k) n) : pull (doubleLoopSquare k) R n a=0 := by
 rw [doubleLoopSquare_eq_comp_diagonal]
 exact commutative_square_pull_zero (doubleLoopMul k) (doubleLoopMul_homotopy_commutative k) n
     hn hsq a

theorem doubleLoopSquare_push_zero_of_cup_squares (k n : ℕ) (hn : 0<n)
 (hsq : ∀ p, 0<p → p+p=n → ∀ a : H (DoubleLoop k) p, ∀ h : p+p=n, cup h a a=0) :
 pushHomology (doubleLoopSquare k) n=0 := by
 rw [doubleLoopSquare_eq_comp_diagonal]
 exact commutative_square_push_zero (doubleLoopMul k) (doubleLoopMul_homotopy_commutative k)
     n hn hsq

theorem doubleLoopSquare_push_zero_below_of_cup_squares (k N : ℕ)
 (hsq : ∀ p, 0<p → p+p≤N → ∀ a : H (DoubleLoop k) p, cup rfl a a=0) :
 ∀ n, 0<n → n≤N → pushHomology (doubleLoopSquare k) n=0 := by
 intro n hn hN
 apply doubleLoopSquare_push_zero_of_cup_squares k n hn
 intro p hp he a h
 subst n
 exact hsq p hp hN a

end TopComb.Hedetniemi.Height
