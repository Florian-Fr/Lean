module

public import TopComb.Hedetniemi.KU.Eta

/-!
# The powered test map and its K-theory class

A product of the pair on `ℂP¹` with the pair of a line bundle `P` defines a class on a smash-type
quotient `SmashComp P hP m k`. The powered test map `poweredTest` pulls this class back to
`2^r · (1 - [P])^k` times a Bott class, so it is not nullhomotopic when this class is nonzero
(`poweredTest_not_null`, and `rp_poweredTest_not_null` for real projective space).
-/

@[expose] public section

noncomputable section
open scoped unitInterval

noncomputable section
namespace TopComb.Hedetniemi.KU
open KTheory Matrix Set Topology
open scoped BigOperators

/-- The constant projection-valued map on `ℂP¹` at the line of the point `cpInfinity`. -/
abbrev cpInfProj : Proj CP1 2 := (cpLine 1).comp (ContinuousMap.const CP1 cpInfinity)

theorem cpInfProj_toK : cpInfProj.toK = (1:K CP1) := by
  obtain ⟨v,hv,hv'⟩ := cpLine_isLine 1 cpInfinity
  calc
    cpInfProj.toK = (Proj.one CP1 1).toK := by
      apply Proj.toK_eq_of_mvnEquiv
      refine ⟨cpInfProj.mul_self,(Proj.one CP1 1).mul_self,fun _ =>
          (unitCol v)ᴴ,continuous_const,?_,?_⟩
      · intro x
        rw [conjTranspose_conjTranspose,unitCol_mul_conjTranspose]
        exact hv'.symm
      · intro x
        change (unitCol v)ᴴ * ((unitCol v)ᴴ)ᴴ = 1
        rw [conjTranspose_conjTranspose]
        exact conjTranspose_unitCol_mul hv
    _ = 1 := by rw [Proj.toK_one,Nat.cast_one]

/-- The scaled pair on `ℂP¹` comparing the tautological line with the constant line at infinity. -/
def cpPair : ScaledPair CP1 (Fin 2) :=
  ScaledPair.ofLines (cpLine 1) cpInfProj (cpLine_isLine 1) ((cpLine_isLine 1).comp _)

theorem cpPair_value : cpPair.value = cpY 1 := by
  change (ScaledPair.ofLines (cpLine 1) cpInfProj _ _).value = cpY 1
  rw [ScaledPair.ofLines_value,cpInfProj_toK]
  rfl

theorem cpPair_infty : cpPair.scale cpInfinity = 1 :=
  ScaledPair.ofLines_scale_eq_one _ _ _ _ _ rfl

section Target
variable {X : Type} [TopologicalSpace X] {N : ℕ} (P : Proj X N)
variable (hP : P.IsLine)
variable (m k : ℕ)

/-- The product of `m` copies of `ℂP¹` and `k` copies of the fiberwise projective line of `P`. -/
abbrev ProductComp := (Fin m→CP1) × (Fin k→LineComp P)

/-- The projection to the `i`-th factor `ℂP¹`. -/
def cpFactor (i : Fin m) : C(ProductComp P m k,CP1) :=
  ⟨fun w => w.1 i,(continuous_apply i).comp continuous_fst⟩

/-- The projection to the `i`-th fiberwise projective line. -/
def lineFactor (i : Fin k) : C(ProductComp P m k,LineComp P) :=
  ⟨fun w => w.2 i,(continuous_apply i).comp continuous_snd⟩

/-- The pullback of `cpPair` along the `i`-th factor `ℂP¹`, packed. -/
abbrev cpPacked (i : Fin m) : PackedPair (ProductComp P m k) :=
  ⟨2,cpPair.comp (cpFactor P m k i)⟩

/-- The pullback of `lineDifference` along the `i`-th fiberwise projective line, packed. -/
abbrev linePacked (i : Fin k) : PackedPair (ProductComp P m k) :=
  ⟨_,(lineDifference P hP).comp (lineFactor P m k i)⟩

/-- The list of the pulled-back scaled pairs of all factors. -/
def prodFactors : List (PackedPair (ProductComp P m k)) :=
  List.ofFn (cpPacked P m k) ++ List.ofFn (linePacked P hP m k)

/-- The product of the scaled pairs of all factors. -/
def productPair : PackedPair (ProductComp P m k) :=
  PackedPair.prodList (prodFactors P hP m k)

/-- The K-theory class of the product scaled pair. -/
def prodClass : K (ProductComp P m k) := (productPair P hP m k).data.value

theorem prodClass_eq :
    prodClass P hP m k =
      (∏ i:Fin m, pull (cpFactor P m k i) (cpY 1)) *
      ∏ i:Fin k, pull (lineFactor P m k i) (lineDifference P hP).value := by
  unfold prodClass productPair
  rw [PackedPair.prodList_value,prodFactors,List.map_append,List.prod_append]
  simp only [List.map_ofFn,List.prod_ofFn,Function.comp_apply,cpPacked,linePacked]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    rw [ScaledPair.comp_value,cpPair_value]
  · apply Finset.prod_congr rfl
    intro i _
    rw [ScaledPair.comp_value]

/-- The closed set where the scale of the product scaled pair is at least one. -/
def fat : Set (ProductComp P m k) :=
  {x | 1 ≤ (productPair P hP m k).data.scale x}

theorem fat_closed : IsClosed (fat P hP m k) :=
  isClosed_le continuous_const (productPair P hP m k).data.cs

theorem scale_ge_factor (L : List (PackedPair (ProductComp P m k))) (x : ProductComp P m k)
    (A : PackedPair (ProductComp P m k)) (hA : A ∈ L) :
    A.data.scale x ≤ (PackedPair.prodList L).data.scale x := by
  induction L with
  | nil => simp at hA
  | cons B L ih =>
    rw [List.mem_cons] at hA
    change _ ≤ B.data.scale x + (PackedPair.prodList L).data.scale x
    rcases hA with rfl|hA
    · exact le_add_of_nonneg_right ((PackedPair.prodList L).data.hs x)
    · exact le_trans (ih hA) (le_add_of_nonneg_left (B.data.hs x))

theorem cpFat (x : ProductComp P m k) (i : Fin m) (hi : x.1 i=cpInfinity) :
    x ∈ fat P hP m k := by
  have hA : cpPacked P m k i ∈ prodFactors P hP m k := by
    simp [prodFactors,List.mem_ofFn]
  have h := scale_ge_factor P m k (prodFactors P hP m k) x _ hA
  have hi' : (cpPacked P m k i).data.scale x=1 := by
    change cpPair.scale (x.1 i)=1
    rw [hi,cpPair_infty]
  rw [hi'] at h
  exact h

theorem lineFat (x : ProductComp P m k) (i : Fin k) (b : X)
    (hi : x.2 i = lineInfinity P hP b) : x ∈ fat P hP m k := by
  have hA : linePacked P hP m k i ∈ prodFactors P hP m k := by
    simp [prodFactors,List.mem_ofFn]
  have h := scale_ge_factor P m k (prodFactors P hP m k) x _ hA
  have hi' : (linePacked P hP m k i).data.scale x=1 := by
    change (lineDifference P hP).scale (x.2 i)=1
    rw [hi,lineDifference_infty]
  rw [hi'] at h
  exact h

/-- The equivalence relation identifying all points of `fat P hP m k`. -/
def collapseSetoid : Setoid (ProductComp P m k) where
  r a b := a=b ∨ a∈fat P hP m k ∧ b∈fat P hP m k
  iseqv := ⟨fun _ => Or.inl rfl,fun h => h.elim (fun h=>Or.inl h.symm) (fun h=>Or.inr h.symm),
    by
      intro a b c h h'
      rcases h with rfl|h
      · exact h'
      rcases h' with rfl|h'
      · exact Or.inr h
      · exact Or.inr ⟨h.1,h'.2⟩⟩

/-- The quotient of `ProductComp P m k` collapsing `fat P hP m k` to a point. -/
def SmashComp := Quotient (collapseSetoid P hP m k)
instance : TopologicalSpace (SmashComp P hP m k) :=
  inferInstanceAs (TopologicalSpace (Quotient (collapseSetoid P hP m k)))

/-- The quotient map onto `SmashComp P hP m k`. -/
def collapse : C(ProductComp P m k,SmashComp P hP m k) := ⟨Quotient.mk _,continuous_quot_mk⟩

theorem collapse_fat (x y : ProductComp P m k)
    (hx : x∈fat P hP m k) (hy : y∈fat P hP m k) :
    collapse P hP m k x = collapse P hP m k y :=
  Quotient.sound (Or.inr ⟨hx,hy⟩)

theorem collapse_quotient : IsQuotientMap (collapse P hP m k) := isQuotientMap_quot_mk

theorem collapsed_class_exists [CompactSpace X] [T2Space X] : ∃ z : K (SmashComp P hP m k),
    pull (collapse P hP m k) z = prodClass P hP m k := by
  apply descends (fat_closed P hP m k) _ (collapse_quotient P hP m k)
  · intro x y h
    exact Quotient.exact h
  · apply ScaledPair.value_restrict_zero
    intro x hx
    exact lt_of_lt_of_le zero_lt_one hx
end Target

section Coordinates
variable (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- The projection from `X × (ℂP¹)ᵐ` to `X`. -/
def cpBase : (m : ℕ) → C(CPProduct X m,X)
  | 0 => ContinuousMap.id X
  | m+1 => (cpBase m).comp (ContinuousMap.fst : C(CPProduct X m × CP1, CPProduct X m))

/-- The coordinate projections from `X × (ℂP¹)ᵐ` to `ℂP¹`. -/
def cpCoord : (m : ℕ) → Fin m → C(CPProduct X m,CP1)
  | 0 => fun i => Fin.elim0 i
  | m+1 => fun i => Fin.lastCases
    (ContinuousMap.snd : C(CPProduct X m × CP1,CP1))
    (fun j => (cpCoord m j).comp (ContinuousMap.fst : C(CPProduct X m × CP1,CPProduct X m))) i

omit [CompactSpace X] [T2Space X] in
theorem cpIterSusp_eq (m : ℕ) (a : K X) :
    cpIterSusp X m a = pull (cpBase X m) a * ∏ i:Fin m, pull (cpCoord X m i) (cpY 1) := by
  induction m with
  | zero =>
    change a = pull (ContinuousMap.id X) a * _
    rw [pull_id]
    simp only [RingHom.id_apply,Finset.univ_eq_empty,Finset.prod_empty,mul_one]
  | succ m ih =>
    let f : C(CPProduct X m × CP1,CPProduct X m) := ContinuousMap.fst
    let g : C(CPProduct X m × CP1,CP1) := ContinuousMap.snd
    have hb : cpBase X (m+1) = (cpBase X m).comp f := rfl
    have hc (i : Fin m) : cpCoord X (m+1) i.castSucc = (cpCoord X m i).comp f := by simp [cpCoord,f]
    have hd : cpCoord X (m+1) (Fin.last m) = g := by simp [cpCoord,g]
    change pull f (cpIterSusp X m a) * pull g (cpY 1) = _
    rw [ih,map_mul,map_prod,Fin.prod_univ_castSucc,hb,hd]
    simp only [hc,pull_comp,RingHom.comp_apply,mul_assoc]

end Coordinates

section Test
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {N : ℕ} (P : Proj X N)
variable (hP : P.IsLine)
variable (m k : ℕ)

/-- The map from `X × (ℂP¹)ᵐ` to `ProductComp P m k` with the zero section in every line factor. -/
def testMap : C(CPProduct X m,ProductComp P m k) :=
  (ContinuousMap.pi (cpCoord X m)).prodMk
    (ContinuousMap.pi (fun _ : Fin k => (lineZero P).comp (cpBase X m)))

omit [CompactSpace X] [T2Space X] in
theorem test_pull (m k : ℕ) :
    pull (testMap P m k) (prodClass P hP m k) =
      cpIterSusp X m ((1-P.toK)^k) := by
  rw [prodClass_eq,map_mul,map_prod,map_prod,cpIterSusp_eq]
  have hc (i : Fin m) : (cpFactor P m k i).comp (testMap P m k) = cpCoord X m i := rfl
  have hl (i : Fin k) : (lineFactor P m k i).comp (testMap P m k)
      = (lineZero P).comp (cpBase X m) := rfl
  simp only [← RingHom.comp_apply,← pull_comp,hc,hl]
  simp only [pull_comp,RingHom.comp_apply,lineDifference_zero,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,
    map_pow]
  rw [mul_comm]

/-- The map applying the `2^r`-th power to the last factor `ℂP¹` of `X × (ℂP¹)^{m+1}`. -/
abbrev lastPower (m r : ℕ) : C(CPProduct X (m+1),CPProduct X (m+1)) :=
  (ContinuousMap.fst : C(CPProduct X m×CP1,CPProduct X m)).prodMk
    ((cpPower r).comp (ContinuousMap.snd : C(CPProduct X m×CP1,CP1)))

omit [CompactSpace X] [T2Space X] in
theorem lastPower_pull (m r : ℕ) (a : K X) :
    pull (lastPower (X:=X) m r) (cpIterSusp X (m+1) a) =
      cpIterSusp X (m+1) ((2:K X)^r * a) := by
  let f : C(CPProduct X m×CP1,CPProduct X m) := ContinuousMap.fst
  let g : C(CPProduct X m×CP1,CP1) := ContinuousMap.snd
  let l : C(CPProduct X m×CP1,CPProduct X m×CP1) := lastPower (X:=X) m r
  have h1 : f.comp l = f := rfl
  have h2 : g.comp l = (cpPower r).comp g := rfl
  have he1 : pull l (pull f (cpIterSusp X m a)) = pull f (cpIterSusp X m a) := by
    change ((pull l).comp (pull f)) _ = _
    rw [← pull_comp,h1]
  have he2 : pull l (pull g (cpY 1)) = (2:K (CPProduct X m×CP1))^r * pull g (cpY 1) := by
    change ((pull l).comp (pull g)) _ = _
    rw [← pull_comp,h2,pull_comp,RingHom.comp_apply,pull_cpPower_cpY,map_mul,map_pow,map_ofNat]
  have he : (2:K X)^r * a = (2^r:ℕ) • a := by simp [nsmul_eq_mul]
  rw [he,map_nsmul]
  change pull l (pull f (cpIterSusp X m a) * pull g (cpY 1)) =
    (2^r:ℕ) • (pull f (cpIterSusp X m a) * pull g (cpY 1))
  rw [map_mul,he1,he2,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

end Test

section NonNull
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem pull_const_eq_rank (y : Y) (u : K Y) :
    pull (ContinuousMap.const X y) u = (K.rankAt y u : K X) := by
  let i : C(Unit,Y) := ContinuousMap.const Unit y
  let j : C(X,Unit) := ContinuousMap.const X ()
  have hc : ContinuousMap.const X y = i.comp j := rfl
  obtain ⟨n,hn⟩ := K.exists_eq_intCast_of_contractible (pull i u)
  have hr : K.rankAt y u = n := calc
    K.rankAt y u = K.rankAt () (pull i u) := (K.rankAt_pull i () u).symm
    _ = K.rankAt () (n : K Unit) := congrArg (K.rankAt ()) hn
    _ = n := map_intCast (K.rankAt ()) n
  rw [hc,pull_comp,RingHom.comp_apply,hn,map_intCast,hr]

variable {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B]
variable {N : ℕ} (P : Proj B N) (hP : P.IsLine)

/-- The test map, the collapse of `testMap` after the power map on the last factor. -/
def poweredTest (m r k : ℕ) : C(CPProduct B (m+1),SmashComp P hP (m+1) k) :=
  (collapse P hP (m+1) k).comp ((testMap P (m+1) k).comp (lastPower (X:=B) m r))

omit [CompactSpace B] [T2Space B] in
theorem rank_iterSusp (m : ℕ) (a : K B) (x : CPProduct B (m+1)) :
    K.rankAt x (cpIterSusp B (m+1) a) = 0 := by
  let f : C(CPProduct B m×CP1,CPProduct B m) := ContinuousMap.fst
  let g : C(CPProduct B m×CP1,CP1) := ContinuousMap.snd
  change K.rankAt x (pull f (cpIterSusp B m a) * pull g (cpY 1))=0
  rw [map_mul,K.rankAt_pull,K.rankAt_pull,rankAt_nilpotent_sq _ _ (cpY_pow_eq_zero 1),mul_zero]

theorem poweredTest_pull (m r k : ℕ) :
    ∃ z : K (SmashComp P hP (m+1) k),
      pull (poweredTest P hP m r k) z =
        cpIterSusp B (m+1) ((2:K B)^r*(1-P.toK)^k) := by
  obtain ⟨z,hz⟩ := collapsed_class_exists P hP (m+1) k
  refine ⟨z,?_⟩
  unfold poweredTest
  rw [pull_comp,RingHom.comp_apply,hz,pull_comp,RingHom.comp_apply,test_pull,lastPower_pull]

instance instCPProductNonempty [Nonempty B] : ∀ n, Nonempty (CPProduct B n)
  | 0 => inferInstanceAs (Nonempty B)
  | n+1 => by
    change Nonempty (CPProduct B n×CP1)
    let := instCPProductNonempty n
    infer_instance

theorem poweredTest_not_null [Nonempty B] (m r k : ℕ)
    (h : (2:K B)^r*(1-P.toK)^k ≠ 0) (y : SmashComp P hP (m+1) k) :
    ¬ (poweredTest P hP m r k).Homotopic (ContinuousMap.const _ y) := by
  obtain ⟨z,hz⟩ := poweredTest_pull P hP m r k
  have hnon : pull (poweredTest P hP m r k) z ≠ 0 := by
    rw [hz]
    intro he
    apply h
    exact cpIterSusp_injective B (m+1) (he.trans (map_zero _).symm)
  intro hh
  have hEq := DFunLike.congr_fun (pull_eq_of_homotopic hh) z
  rw [pull_const_eq_rank] at hEq
  let x : CPProduct B (m+1) := Classical.arbitrary _
  have he := congrArg (K.rankAt x) hEq
  rw [hz,rank_iterSusp,map_intCast] at he
  have he' : K.rankAt y z=0 := by exact_mod_cast he.symm
  exact hnon (hEq.trans (by rw [he',Int.cast_zero]))

end NonNull

theorem rpLine_isLine (h : ℕ) : (rpLineC (2*h+1)).IsLine := by
  intro x
  induction x using TauCeti.RealProjectiveSpace.inductionOn with
  | h u => exact ⟨complexifyVec u,complexifyVec_dotProduct u,rpLineC_mk _ _⟩

/-- The powered test map over real projective space is not nullhomotopic. -/
theorem rp_poweredTest_not_null (m r k : ℕ) (hk : 0<k)
    (y : SmashComp (rpLineC (2*(k+r)+1)) (rpLine_isLine (k+r)) (m+1) k) :
    ¬ (poweredTest (rpLineC (2*(k+r)+1)) (rpLine_isLine (k+r)) m r k).Homotopic
      (ContinuousMap.const _ y) := poweredTest_not_null _ _ _ _ _ (required_euler_nonzero k r hk) y

end TopComb.Hedetniemi.KU
