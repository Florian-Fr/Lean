module

public import TopComb.Heawood.Rank.AmbientLift
public import TopComb.Heawood.Rank.GenericCompletion
public import TopComb.Heawood.Rank.LowerExtraction
public import TopComb.Heawood.Rank.Octahedra
public import TopComb.Heawood.Rank.RankBounds

/-!
# The rank of admissible forms

Let `I` be a finite set with `d + 1` elements, `m ≥ 3`, `n = m + 1`, and `F` a field of
characteristic two. A form `B` on `(Fin m)^I` is admissible if it is symmetric, independent, and
for every `j ∈ I` the symmetrization over all coordinates but `j` is the product form.

* `TopComb.Heawood.Main.admissible_rank_bound`:
  `n ^ (d+1) ≤ 2 ^ ((d+1)^2 - 1) * (rank B + (2(d+1)+1) n ^ d)`.
* `TopComb.Heawood.Main.admissible_rank_large`: `n ^ (d+1) ≤ 2 ^ ((d+1)^2) * rank B` for
  `n ≥ (2(d+1)+1) 2 ^ ((d+1)^2)`.
* `TopComb.Heawood.Main.octahedron_rank_bound`: the first bound for the rank of a symmetric
  additive octahedral matrix that vanishes on disjoint octahedra and is anchored nontrivial, for
  `d ≥ 1`.
* `TopComb.Heawood.Main.octahedron_gram_large`: for such a matrix of the form `Y^T G Y` with `G`
  of size `r`, `n ^ (d+1) ≤ 2 ^ ((d+1)^2) * r` for large `n`.

The proof is an induction on `d`: the generic completion of
`TopComb.Heawood.GenericCompletion.generic_rank_completion`, applied to an ambient lift, gives
admissible forms in one coordinate less over a field of rational functions.
-/

@[expose] public section

namespace TopComb.Heawood.Main
open scoped BigOperators
open LowerExtraction
open GenericCompletion

universe u
variable {F I : Type u} [Field F] [CharP F 2] [Fintype I] [DecidableEq I]
variable {m : ℕ}

/-- A form is admissible if it is symmetric, independent, and all its partial symmetrizations over
the coordinates other than one coordinate are the product form. -/
def Admissible (B : Matrix (Ix I m) (Ix I m) F) : Prop :=
  (∀ x y, B x y=B y x) ∧ isIndependent B ∧
  (∀ (j:I) x y, symSum (Finset.univ.erase j) B x y=productC x y)

theorem admissible_decomp (hm : 3≤m) {B : Matrix (Ix I m) (Ix I m) F}
    (hB : Admissible B) : ∃ X : Family I m F, B=assemble X := by
  have hp : Geometric.ProductIndependentOn B := hB.2.1
  obtain ⟨X,hX⟩ := Geometric.productIndependentOn_hasDecomp hm hp
  exact ⟨X,by ext x y; exact hX x y⟩

theorem rest_card (j : I) : Fintype.card (Rest I j) = Fintype.card I-1 := by
  classical
  rw [Fintype.card_subtype_compl (fun k:I=>k=j)]
  simp

omit [CharP F 2] in
theorem base_rank {B : Matrix (Ix I m) (Ix I m) F}
    (hI : Fintype.card I=1) (hB : Admissible B) : m+1≤B.rank+2 := by
  classical
  let _ : Unique I := Classical.choice (Fintype.card_eq_one_iff_nonempty_unique.mp hI)
  let j : I := default
  have hs : (Finset.univ.erase j : Finset I)=∅ := by
    simp [j]
  have he : ∀ x y, B x y=productC (K:=F) x y := by
    intro x y
    have hh := hB.2.2 j x y
    rw [hs] at hh
    have hswap (a b : Ix I m) : swapRow ∅ a b=a := by
      funext i
      simp [swapRow]
    simpa only [symSum,Finset.powerset_empty,Finset.sum_singleton,hswap] using hh
  have hsub : B.submatrix (fun a:Fin m => fun _=>a) (fun a:Fin m =>fun _=>a) =
      (fun a b : Fin m => if a=b then (0:F) else 1) := by
    ext a b
    change B (fun _=>a) (fun _=>b)=_
    rw [he]
    simp [productC,offdiag]
  have hr := Matrix.rank_submatrix_le B (fun a:Fin m => fun _=>a) (fun a:Fin m =>fun _=>a)
  rw [hsub] at hr
  have hh := Heawood.rank_offdiag_lower (I:=Fin m) (K:=F)
  simp only [Fintype.card_fin] at hh
  omega

/-- Uniform algebraic step with exact rank witnesses. -/
def StepData (m : ℕ) : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (F : Type u) [Field F] [CharP F 2]
    (B : Matrix (Ix I m) (Ix I m) F), 2≤Fintype.card I → Admissible B →
    ∃ (j : I)
      (Y : Fin (m+1) → Matrix (Ix (Rest I j) m) (Ix (Rest I j) m)
                           (GenericField F (Rest I j) (Fin (m+1))))
      (r : Fin (m+1) → ℕ),
      let _ : CharP (GenericField F (Rest I j) (Fin (m+1))) 2 :=
        genericField_char_two F (Rest I j) (Fin (m+1))
      (∀ v, Admissible (Y v)) ∧
      (∀ v,(Y v).rank≤2^Fintype.card I*r v) ∧
      (∑ v,r v) ≤ 2^(Fintype.card I-1)*
       (B.rank+2*((m+1)^Fintype.card I-m^Fintype.card I))

/-- The rank bound for admissible forms, by induction on the number of coordinates, from the
induction step `StepData`. -/
theorem rank_bound_from_step (m : ℕ) (step : StepData.{u} m) :
    ∀ d : ℕ, ∀ (I : Type u) [Fintype I] [DecidableEq I]
      (F : Type u) [Field F] [CharP F 2]
      (B : Matrix (Ix I m) (Ix I m) F),
      Fintype.card I=d+1 → Admissible B →
      (m+1)^(d+1) ≤ 2^((d+1)^2-1)*(B.rank+(2*(d+1)+1)*(m+1)^d) := by
  intro d
  induction d with
  | zero =>
    intro I _ _ F _ _ B hc hB
    simpa using (base_rank hc hB).trans (by omega : B.rank+2≤B.rank+3)
  | succ d ih =>
    intro I _ _ F _ _ B hc hB
    change Fintype.card I=d+2 at hc
    obtain ⟨j,Y,r,hY,hR,hblocks⟩ := step I F B (by omega) hB
    let _ : CharP (GenericField F (Rest I j) (Fin (m+1))) 2 :=
      genericField_char_two F (Rest I j) (Fin (m+1))
    have hcj : Fintype.card (Rest I j)=d+1 := by rw [rest_card,hc]; omega
    have hbr : (∑ v,r v)≤2^(d+1)*(B.rank+2*((m+1)^(d+1+1)-m^(d+1+1))) := by
      rw [hc] at hblocks
      simpa using hblocks
    have hlow : ∀ v, (m+1)^(d+1)≤2^((d+1)^2-1)*
        (2^(d+1+1)*r v+(2*(d+1)+1)*(m+1)^(d+1-1)) := by
      intro v
      have h := ih (Rest I j) (GenericField F (Rest I j) (Fin (m+1))) (Y v) hcj (hY v)
      have hv := hR v
      rw [hc] at hv
      exact h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hv _))
    apply rank_inductive_step (d+1) (m+1) B.rank r (by omega) (by simp) ?_ hlow
    simpa using hbr

set_option maxHeartbeats 2000000 in
/-- The induction step, using the generic completion and ambient lift. -/
theorem step_data (m : ℕ) (hm : 3≤m) : StepData.{u} m := by
  intro I _ _ F _ _ B hc hB
  classical
  obtain ⟨X, rfl⟩ := admissible_decomp hm hB
  have hn : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let j := Classical.choice hn
  let K := GenericField F (Rest I j) (Fin (m+1))
  let f : F →+* K := genericEmbed F (Rest I j) (Fin (m+1))
  let _ : CharP K 2 := genericField_char_two F (Rest I j) (Fin (m+1))
  let Ya : AmbientLift.AmbientFamily I m F := fun i v => AmbientLift.liftLower (X i v)
  let M := AmbientLift.ambientAssemble Ya
  let t := genericT F (Rest I j) (Fin (m+1))
  let blocks := AmbientLift.weightedBlocks f Ya j t
  let r := fun v => (blocks v).rank
  have hz : ∀ v, ∃ Z : Matrix (Ix (Rest I j) (m+1)) (Ix (Rest I j) (m+1)) K,
      (∀ x y,(∀ i,x i≠y i) → Z x y=f (Ya j v x y)) ∧
      Z.rank≤2^Fintype.card (Rest I j)*r v := by
    intro v
    exact generic_rank_completion F (Rest I j) (Fin (m+1)) (Ya j v)
  choose Z hZeq hZR using hz
  let T := AmbientLift.tensorT (F:=K) (Rest I j) m
  let Y := fun v => symmetrize (T.transpose * Z v * T)
  have hY : ∀ v, Admissible (Y v) := by
    intro v
    let D := Z v - (Ya j v).map f
    have hD : ∀ x y,(∀ i,x i≠y i)→D x y=0 := by
      intro x y hd
      change Z v x y-f (Ya j v x y)=0
      rw [hZeq v x y hd,sub_self]
    obtain ⟨W,hW⟩ := AmbientLift.restrict_supported_decomposition D hD
    have hL : T.transpose * (Ya j v).map f * T = (X j v).map f := by
      change T.transpose * (AmbientLift.liftLower (X j v)).map f * T = _
      rw [AmbientLift.liftLower_map]
      exact AmbientLift.restrict_liftLower ((X j v).map f)
    have hcorr : T.transpose * Z v * T = mapFamily f X j v + assemble W := by
      change T.transpose * D * T = AmbientLift.assemble W at hW
      change T.transpose * (Z v - (Ya j v).map f) * T = AmbientLift.assemble W at hW
      rw [Matrix.mul_sub,Matrix.sub_mul,hL] at hW
      exact (sub_eq_iff_eq_add.mp hW).trans (add_comm _ _)
    have h := lower_completed (by omega) (mapFamily f X)
      (map_symmetric f X hB.1) (map_half f X hB.2.2) j v W
      (T.transpose * Z v * T) hcorr
    exact ⟨symmetrize_symmetric _,h⟩
  have hYR : ∀ v, (Y v).rank ≤ 2^Fintype.card I * r v := by
    intro v
    let V := T.transpose * Z v * T
    have hV : V.rank≤(Z v).rank := by
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    have ha : (Y v).rank≤2*V.rank := by
      change (V+V.transpose).rank≤2*V.rank
      have h := Heawood.rank_add_le V V.transpose
      rw [Matrix.rank_transpose] at h
      omega
    have h := ha.trans (Nat.mul_le_mul_left 2 (hV.trans (hZR v)))
    have hj : Fintype.card I=Fintype.card (Rest I j)+1 := by rw [rest_card]; omega
    rw [hj,pow_succ]
    calc
      (Y v).rank ≤ 2 * (2^Fintype.card (Rest I j) * r v) := h
      _ = (2^Fintype.card (Rest I j)*2)*r v := by ring
  have hM : M.rank ≤ (assemble X).rank+2*((m+1)^Fintype.card I-m^Fintype.card I) := by
    let T0 := AmbientLift.tensorT (F:=F) I m
    have ht0 : T0.rank=Fintype.card (Ix I m) := AmbientLift.tensorT_full_rank
    have h := Heawood.rank_restriction_codimension M T0 ht0
    have hres : T0.transpose * M * T0 = assemble X := AmbientLift.restrict_ambientLift X
    rw [hres] at h
    simpa only [Ix,Fintype.card_fun,Fintype.card_fin] using h
  let U : I → Fin (m+1) → K := fun i => if hi:i=j then fun _=>0 else t ⟨i,hi⟩
  have hU : ∀ i : Rest I j, t i=U i.val := by
    intro i
    simp [U,i.property]
  have hW := Heawood.rank_weighted_le (Finset.univ.erase j) (fun i x=>U i (x i)) (M.map f)
  have hblk : Heawood.weighted (Finset.univ.erase j) (fun i x=>U i (x i)) (M.map f) =
      (Matrix.blockDiagonal blocks).submatrix (AmbientLift.blockEquiv j)
        (AmbientLift.blockEquiv j) := by
    rw [← AmbientLift.weighted_blockDiagonal f Ya j t]
    ext x y
    change f (M x y)* (∏ i∈Finset.univ.erase j,(U i (x i)-U i (y i))) =
      f (M x y)*AmbientLift.weightOther j t x y
    rw [AmbientLift.weightOther_eq_erase j t U hU]
  have hbRank : ((Matrix.blockDiagonal blocks).submatrix (AmbientLift.blockEquiv j)
      (AmbientLift.blockEquiv j)).rank=∑ v,r v := by
    change (Matrix.reindex (AmbientLift.blockEquiv j).symm (AmbientLift.blockEquiv j).symm
      (Matrix.blockDiagonal blocks)).rank=_
    rw [Matrix.rank_reindex,Heawood.rank_blockDiagonal]
  rw [hblk,hbRank,square_rank_map f M] at hW
  simp only [Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ] at hW
  exact ⟨j,Y,r,hY,hYR,hW.trans (Nat.mul_le_mul_left _ hM)⟩

/-- The rank bound for admissible forms, for every finite nonempty coordinate set and every field
of characteristic two. Here `n = m + 1` is the number of labels. -/
theorem admissible_rank_bound (hm : 3≤m) (d : ℕ)
    (B : Matrix (Ix I m) (Ix I m) F)
    (hc : Fintype.card I=d+1) (hB : Admissible B) :
    (m+1)^(d+1) ≤ 2^((d+1)^2-1)*(B.rank+(2*(d+1)+1)*(m+1)^d) := by
  exact rank_bound_from_step m (step_data m hm) d I F B hc hB

/-- For `m + 1 ≥ (2(d+1)+1) 2 ^ ((d+1)^2)` the rank bound takes the form
`(m+1) ^ (d+1) ≤ 2 ^ ((d+1)^2) * rank B`. -/
theorem admissible_rank_large (hm : 3≤m) (d : ℕ)
    (B : Matrix (Ix I m) (Ix I m) F)
    (hc : Fintype.card I=d+1) (hB : Admissible B)
    (hlarge : (2*(d+1)+1)*2^((d+1)^2)≤m+1) :
    (m+1)^(d+1) ≤ 2^((d+1)^2)*B.rank := by
  exact rank_recurrence_large (m+1) d (fun _=>B.rank)
    (admissible_rank_bound hm d B hc hB) hlarge

section GeometricApplication
variable {F₀ : Type} [Field F₀] [CharP F₀ 2]

/-- The rank bound for a symmetric additive octahedral matrix that vanishes on pairs of octahedra
disjoint in every coordinate and is anchored nontrivial. -/
theorem octahedron_rank_bound {d : ℕ} (hm : 3≤m) (hd : 1≤d)
    (A : Matrix (Geometric.Oct (d+1) m) (Geometric.Oct (d+1) m) F₀)
    (hadd : Geometric.OctAdditive A)
    (hsym : ∀ P Q,A P Q=A Q P)
    (hind : ∀ P Q,(∀ j,Geometric.disjoint (P j) (Q j))→A P Q=0)
    (hnon : Geometric.anchoredNontrivial A) :
    (m+1)^(d+1) ≤ 2^((d+1)^2-1)*(A.rank+(2*(d+1)+1)*(m+1)^d) := by
  obtain ⟨hdec,hs,hh,hr⟩ := Geometric.octahedron_translation (by omega) hm A hadd hsym hind hnon
  have hB : Admissible (Geometric.based A) :=
    ⟨hs,fun w hw=>Geometric.deletedDecomp_annihilation hdec w hw,hh⟩
  have h := admissible_rank_bound hm d (Geometric.based A) (by simp) hB
  rw [hr] at h
  exact h

/-- The size of a Gram matrix `G` with `Y^T G Y` a symmetric additive octahedral matrix that is
independent and anchored nontrivial: `(m+1) ^ (d+1) ≤ 2 ^ ((d+1)^2) * r` for large `m`. -/
theorem octahedron_gram_large {d r : ℕ} (hm : 3≤m) (hd : 1≤d)
    (Y : Matrix (Fin r) (Geometric.Oct (d+1) m) F₀)
    (G : Matrix (Fin r) (Fin r) F₀)
    (hadd : Geometric.OctAdditive (Y.transpose * G * Y))
    (hsym : ∀ P Q,(Y.transpose * G * Y) P Q=(Y.transpose * G * Y) Q P)
    (hind : ∀ P Q,(∀ j,Geometric.disjoint (P j) (Q j))→(Y.transpose * G * Y) P Q=0)
    (hnon : Geometric.anchoredNontrivial (Y.transpose * G * Y))
    (hlarge : (2*(d+1)+1)*2^((d+1)^2)≤m+1) :
    (m+1)^(d+1) ≤ 2^((d+1)^2)*r := by
  have h := octahedron_rank_bound hm hd (Y.transpose * G * Y) hadd hsym hind hnon
  have hr := Geometric.gram_rank Y G
  exact (rank_recurrence_large (m+1) d (fun _=>(Y.transpose * G * Y).rank) h hlarge).trans
    (Nat.mul_le_mul_left _ hr)

end GeometricApplication

end TopComb.Heawood.Main
