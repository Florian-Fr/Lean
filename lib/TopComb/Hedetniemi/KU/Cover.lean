module

public import TopComb.Hedetniemi.KU.RawObstruction

/-!
# No equivariant homotopy between the powered line and the identity

Cut coordinates along a unit vector and frames of complex lines turn an equivariant family on the
sphere bundle into a raw family on the base. Hence there is no family of the form considered over
the real projective space with the required endpoints (`no_sphere_family`,
`no_rp_sphere_family`).
-/

@[expose] public section

noncomputable section
open scoped unitInterval

noncomputable section
namespace TopComb.Hedetniemi.KU
open Matrix WithLp
open scoped unitInterval

section Cut
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The coefficient `⟪e, x⟫` of `x` along `e`. -/
def coef (e x : E) : ℂ := inner ℂ e x
/-- The component `x - ⟪e, x⟫ e` of `x` orthogonal to `e`. -/
def cut (e x : E) : E := x - coef e x • e

theorem coef_cut (e x : E) (he : ‖e‖=1) : coef e (cut e x)=0 := by
  unfold coef cut
  rw [inner_sub_right,inner_smul_right,inner_self_eq_one_of_norm_eq_one he,mul_one]
  simp [coef]

theorem cut_cut (e x : E) (he : ‖e‖=1) : cut e (cut e x)=cut e x := by
  rw [cut,coef_cut e x he,zero_smul,sub_zero]

theorem coef_self (e : E) (he : ‖e‖=1) : coef e e=1 := inner_self_eq_one_of_norm_eq_one he
theorem coef_smul (e x : E) (a : ℂ) : coef e (a•x)=a*coef e x := inner_smul_right _ _ _
theorem coef_add (e x y : E) : coef e (x+y)=coef e x+coef e y := inner_add_right _ _ _
theorem coef_sub (e x y : E) : coef e (x-y)=coef e x-coef e y := inner_sub_right _ _ _
theorem coef_neg (e x : E) : coef (-e) (-x)=coef e x := by simp [coef]
theorem coef_zero (e : E) : coef e 0=0 := inner_zero_right _

theorem cut_smul (e x : E) (a : ℂ) : cut e (a•x)=a•cut e x := by
  unfold cut
  rw [coef_smul,smul_sub,smul_smul]

theorem cut_add (e x y : E) : cut e (x+y)=cut e x+cut e y := by
  unfold cut
  rw [coef_add,add_smul]
  abel

theorem cut_sub (e x y : E) : cut e (x-y)=cut e x-cut e y := by
  unfold cut
  rw [coef_sub,sub_smul]
  abel

theorem cut_zero (e : E) : cut e 0=0 := by simp [cut,coef]
theorem cut_self (e : E) (he : ‖e‖=1) : cut e e=0 := by
  rw [cut,coef_self e he,one_smul,sub_self]
theorem cut_neg (e x : E) : cut (-e) (-x) = -cut e x := by
  unfold cut
  rw [coef_neg,smul_neg,neg_sub_neg]
  abel

theorem coef_eq_zero_cut_eq_zero {e x : E} (h1 : coef e x=0) (h2 : cut e x=0) : x=0 := by
  simpa [cut,h1] using h2

theorem continuous_coef : Continuous (fun p : E×E => coef p.1 p.2) :=
  continuous_fst.inner continuous_snd
theorem continuous_cut : Continuous (fun p : E×E => cut p.1 p.2) :=
  continuous_snd.sub (continuous_coef.smul continuous_fst)

end Cut

section Frame
variable {Z E F : Type} [TopologicalSpace Z]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A unit vector field `e` on `Z` with families of linear maps `T` and left inverses `A`. -/
structure Frame (Z E F : Type) [TopologicalSpace Z]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] where
  /-- The unit vector field. -/
  e : C(Z,E)
  /-- The family of linear maps from `E` to `F`. -/
  T : Z→E→ₗ[ℂ]F
  /-- The family of left inverses of `T`. -/
  A : Z→F→ₗ[ℂ]E
  e_unit : ∀ z, ‖e z‖=1
  contT : Continuous fun p:Z×E => T p.1 p.2
  contA : Continuous fun p:Z×F => A p.1 p.2
  leftInv : ∀ z v, A z (T z v)=v

namespace Frame
variable (D : Frame Z E F)

/-- The component orthogonal to `e z` of `A z w`. -/
def proj (z : Z) (w : F) : E := cut (D.e z) (D.A z w)
/-- The part `w - T z (proj z w)` of `w` not seen by `proj`. -/
def other (z : Z) (w : F) : F := w-D.T z (D.proj z w)
/-- The vector `a • e z + proj z w` of `E`. -/
def encode (z : Z) (a : ℂ) (w : F) : E := a•D.e z+D.proj z w
/-- The vector `T z (cut (e z) y) + other z w` of `F`. -/
def decode (z : Z) (y : E) (w : F) : F := D.T z (cut (D.e z) y)+D.other z w

theorem proj_coef (z : Z) (w : F) : coef (D.e z) (D.proj z w)=0 :=
  coef_cut _ _ (D.e_unit z)
theorem proj_cut (z : Z) (w : F) : cut (D.e z) (D.proj z w)=D.proj z w :=
  cut_cut _ _ (D.e_unit z)
theorem proj_other (z : Z) (w : F) : D.proj z (D.other z w)=0 := by
  unfold proj other
  rw [map_sub,D.leftInv,cut_sub,D.proj_cut]
  simp [proj]

theorem encode_coef (z : Z) (a : ℂ) (w : F) : coef (D.e z) (D.encode z a w)=a := by
  rw [encode,coef_add,coef_smul,coef_self _ (D.e_unit z),D.proj_coef,mul_one,add_zero]

theorem encode_cut (z : Z) (a : ℂ) (w : F) : cut (D.e z) (D.encode z a w)=D.proj z w := by
  rw [encode,cut_add,cut_smul,cut_self _ (D.e_unit z),smul_zero,zero_add,D.proj_cut]

theorem decode_proj (z : Z) (y : E) (w : F) : D.proj z (D.decode z y w)=cut (D.e z) y := by
  unfold proj decode
  rw [map_add,D.leftInv,cut_add,cut_cut _ _ (D.e_unit z)]
  change cut (D.e z) y + D.proj z (D.other z w)=_
  rw [D.proj_other,add_zero]

theorem decode_power (z : Z) (a : ℂ) (w : F) :
    D.decode z (D.encode z a w) w=w := by
  rw [decode,D.encode_cut,other]
  abel

theorem proj_zero (z : Z) : D.proj z 0=0 := by simp [proj,cut_zero]
theorem other_zero (z : Z) : D.other z 0=0 := by simp [other,D.proj_zero]
theorem encode_zero (z : Z) : D.encode z 0 0=0 := by simp [encode,D.proj_zero]
theorem decode_zero (z : Z) : D.decode z 0 0=0 := by simp [decode,cut_zero,D.other_zero]

theorem compensated_zero (z : Z) (a : ℂ) (w : F) (y : E)
    (hy : y=0↔D.encode z a w=0) :
    (coef (D.e z) y=0 ∧ D.decode z y w=0) ↔ a=0 ∧ w=0 := by
  constructor
  · rintro ⟨hc,hd⟩
    have hcut := D.decode_proj z y w
    rw [hd,D.proj_zero] at hcut
    have hy0 := coef_eq_zero_cut_eq_zero hc hcut.symm
    have hv := hy.mp hy0
    have ha := D.encode_coef z a w
    rw [hv,coef_zero] at ha
    have hu := D.encode_cut z a w
    rw [hv,cut_zero] at hu
    have ho : D.other z w=0 := by simpa [decode,hy0,cut_zero] using hd
    rw [other,← hu,map_zero,sub_zero] at ho
    exact ⟨ha.symm,ho⟩
  · rintro ⟨rfl,rfl⟩
    have hy0 := hy.mpr (D.encode_zero z)
    rw [hy0,coef_zero,D.decode_zero]
    simp

theorem continuous_proj : Continuous (fun p : Z×F => D.proj p.1 p.2) :=
  continuous_cut.comp ((D.e.continuous.comp continuous_fst).prodMk D.contA)
theorem continuous_other : Continuous (fun p : Z×F => D.other p.1 p.2) :=
  continuous_snd.sub (D.contT.comp (continuous_fst.prodMk D.continuous_proj))
theorem continuous_encode : Continuous (fun p : Z × ℂ × F => D.encode p.1 p.2.1 p.2.2) :=
  ((continuous_fst.comp continuous_snd).smul (D.e.continuous.comp continuous_fst)).add
    (D.continuous_proj.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
theorem continuous_decode : Continuous (fun p : Z×E×F => D.decode p.1 p.2.1 p.2.2) :=
  (D.contT.comp (continuous_fst.prodMk (continuous_cut.comp
    ((D.e.continuous.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))))).add
    (D.continuous_other.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

variable (τ : Z→Z)
variable (he : ∀ z,D.e (τ z)=-D.e z) (hT : ∀ z, D.T (τ z)=-D.T z) (hA : ∀ z,D.A (τ z)=-D.A z)

include he hA in
theorem proj_odd (z : Z) (w : F) : D.proj (τ z) w = -D.proj z w := by
  rw [proj,proj,he,hA,LinearMap.neg_apply,cut_neg]

include he hT hA in
theorem other_even (z : Z) (w : F) : D.other (τ z) w=D.other z w := by
  rw [other,other,D.proj_odd τ he hA,hT,LinearMap.neg_apply,map_neg,neg_neg]

include he hA in
theorem encode_odd (z : Z) (a : ℂ) (w : F) : D.encode (τ z) a w = -D.encode z a w := by
  rw [encode,encode,he,D.proj_odd τ he hA,smul_neg,neg_add]

include he hT hA in
theorem decode_even (z : Z) (y : E) (w : F) : D.decode (τ z) (-y) w=D.decode z y w := by
  rw [decode,decode,he,cut_neg,hT,LinearMap.neg_apply,map_neg,neg_neg,D.other_even τ he hT hA]

end Frame
end Frame
end TopComb.Hedetniemi.KU
noncomputable section
namespace TopComb.Hedetniemi.KU
open KTheory Metric Set Topology Matrix WithLp
open scoped unitInterval

section Cover
variable {B Z E : Type} [TopologicalSpace B] [TopologicalSpace Z]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] {L : ℕ}
variable (P : Proj B L) (hP : P.IsLine)
variable (m k r : ℕ)
variable (q : C(Z,B)) (τ : Z→Z)
variable (hq : IsOpenQuotientMap q)
variable (hqfib : ∀ z z', q z=q z' → z'=z ∨ z'=τ z)
variable (D : Frame Z E (Fin m→ℂ))
variable (he : ∀ z,D.e (τ z)=-D.e z)
variable (hT : ∀ z,D.T (τ z)=-D.T z)
variable (hA : ∀ z,D.A (τ z)=-D.A z)
variable (l : C(Z,EuclideanSpace ℂ (Fin L)))
variable (lunit : ∀ z, ‖l z‖=1)
variable (lodd : ∀ z,l (τ z)=-l z)
variable (lfix : ∀ z,P (q z) *ᵥ ofLp (l z)=ofLp (l z))

/-- Continuous families over `I × Z` of maps from `E` to `E × ℂᵏ`. -/
abbrev SphereFamily := C((I×Z)×E,E×(Fin k→ℂ))
variable (H : SphereFamily (Z:=Z) (E:=E) k)
variable (Hodd : ∀ t z x,H ((t,τ z),-x)= -H ((t,z),x))
variable (Hzero : ∀ t z x,H ((t,z),x)=0↔x=0)
variable (H0 : ∀ z x,H ((0,z),x)=
  (powRad r (coef (D.e z) x)•D.e z+cut (D.e z) x,0))
variable (H1 : ∀ z x,H ((1,z),x)=((‖x‖:ℂ)•D.e z,0))

/-- The point of `I × Z × E` encoded by a raw input vector. -/
def inputFamily (a : (I×Z)×RawIn m) : (I×Z)×E :=
  (a.1,D.encode a.1.2 (a.2 (Fin.last m)) (fun i => a.2 i.castSucc))

theorem inputFamily_cont : Continuous (inputFamily m D) := by
  unfold inputFamily
  have h : Continuous (fun a : (I×Z)×RawIn m => D.encode a.1.2 (a.2 (Fin.last m))
      (fun i => a.2 i.castSucc)) :=
    by
      let f : ((I×Z)×RawIn m) → Z × ℂ × (Fin m→ℂ) :=
        fun a => (a.1.2,a.2 (Fin.last m),fun i => a.2 i.castSucc)
      have hf : Continuous f := (continuous_snd.comp continuous_fst).prodMk
        (((continuous_apply _).comp continuous_snd).prodMk (continuous_pi fun (i : Fin m) =>
          (continuous_apply i.castSucc).comp continuous_snd))
      exact D.continuous_encode.comp hf
  exact continuous_fst.prodMk h

/-- The raw family obtained from a sphere family by encoding inputs and decoding outputs. -/
def compensated (a : (I×Z)×RawIn m) : RawOut m k L :=
  let y := H (inputFamily m D a)
  (Fin.lastCases (coef (D.e a.1.2) y.1) (D.decode a.1.2 y.1 (fun i => a.2 i.castSucc)),
    fun i => y.2 i • l a.1.2)

theorem compensated_cont : Continuous (compensated m k D l H) := by
  have hy : Continuous (fun a : (I×Z)×RawIn m => H (inputFamily m D a)) :=
    H.continuous.comp (inputFamily_cont m D)
  have hd : Continuous (fun a : (I×Z)×RawIn m =>
      D.decode a.1.2 (H (inputFamily m D a)).1 (fun i => a.2 i.castSucc)) :=
    D.continuous_decode.comp ((continuous_snd.comp continuous_fst).prodMk
      ((continuous_fst.comp hy).prodMk (continuous_pi fun i =>
        (continuous_apply i.castSucc).comp continuous_snd)))
  unfold compensated
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      exact continuous_coef.comp ((D.e.continuous.comp (continuous_snd.comp continuous_fst)).prodMk
        (continuous_fst.comp hy))
    | cast i =>
      simp only [Fin.lastCases_castSucc]
      exact (continuous_apply i).comp hd
  · exact continuous_pi fun i => ((continuous_apply i).comp (continuous_snd.comp hy)).smul
      (l.continuous.comp (continuous_snd.comp continuous_fst))

include Hzero lunit in
theorem compensated_zero (a : (I×Z)×RawIn m) :
    compensated m k D l H a=0↔a.2=0 := by
  obtain ⟨⟨t,z⟩,v⟩ := a
  let u := D.encode z (v (Fin.last m)) (fun i => v i.castSucc)
  let y := H ((t,z),u)
  constructor
  · intro h
    change ((Fin.lastCases (coef (D.e z) y.1) (D.decode z y.1 (fun i=>v i.castSucc)),
      fun i=>y.2 i•l z) : RawOut m k L)=0 at h
    have ha : coef (D.e z) y.1=0 := by
      have ha := congrArg (fun p : RawOut m k L => p.1 (Fin.last m)) h
      simpa only [Fin.lastCases_last,Prod.fst_zero,Pi.zero_apply] using ha
    have hw : D.decode z y.1 (fun i=>v i.castSucc)=0 := by
      funext i
      have hw := congrArg (fun p : RawOut m k L => p.1 i.castSucc) h
      simpa only [Fin.lastCases_castSucc,Prod.fst_zero,Pi.zero_apply] using hw
    have hn : y.2=0 := by
      funext i
      have hn := congrArg (fun p : RawOut m k L => p.2 i) h
      change y.2 i•l z=0 at hn
      rcases smul_eq_zero.mp hn with hn|hn
      · exact hn
      · have hl := lunit z
        rw [hn,norm_zero] at hl
        norm_num at hl
    have hh : y.1=0 ↔ u=0 := by
      rw [← Hzero t z u]
      change y.1=0 ↔ y=0
      exact ⟨fun h=>Prod.ext h hn,fun h=>congrArg Prod.fst h⟩
    obtain ⟨hvl,hvw⟩ := (D.compensated_zero z _ _ _ hh).mp ⟨ha,hw⟩
    funext i
    induction i using Fin.lastCases with
    | last => exact hvl
    | cast i => exact congrFun hvw i
  · intro hv
    change v=0 at hv
    have hu : u=0 := by
      change D.encode z (v (Fin.last m)) (fun i=>v i.castSucc)=0
      rw [hv]
      exact D.encode_zero z
    have hy : y=0 := (Hzero t z u).2 hu
    change ((Fin.lastCases (coef (D.e z) y.1) (D.decode z y.1 (fun i=>v i.castSucc)),
      fun i=>y.2 i•l z) : RawOut m k L)=0
    rw [hy,hv]
    apply Prod.ext
    · funext i
      induction i using Fin.lastCases with
      | last => simp [coef_zero]
      | cast i =>
        simp only [Fin.lastCases_castSucc,Prod.fst_zero,Pi.zero_apply]
        exact congrFun (D.decode_zero z) i
    · funext i
      simp

include he hT hA Hodd lodd in
theorem compensated_even (t : I) (z : Z) (v : RawIn m) :
    compensated m k D l H ((t,τ z),v)=compensated m k D l H ((t,z),v) := by
  unfold compensated inputFamily
  rw [D.encode_odd τ he hA,Hodd,he]
  apply Prod.ext
  · funext i
    induction i using Fin.lastCases with
    | last => simp [coef_neg]
    | cast i =>
      simp only [Fin.lastCases_castSucc,Prod.fst_neg]
      exact congrFun (D.decode_even τ he hT hA z _ _) i
  · funext i
    change (-((H ((t,z),D.encode z (v (Fin.last m)) (fun i=>v i.castSucc))).2) i) • l (τ z) =
      (H ((t,z),D.encode z (v (Fin.last m)) (fun i=>v i.castSucc))).2 i • l z
    rw [lodd]
    simp

include lfix in
theorem compensated_line (a : (I×Z)×RawIn m) (i : Fin k) :
    P (q a.1.2) *ᵥ ofLp ((compensated m k D l H a).2 i)=
      ofLp ((compensated m k D l H a).2 i) := by
  change P (q a.1.2) *ᵥ ofLp ((H (inputFamily m D a)).2 i•l a.1.2) = _
  rw [WithLp.ofLp_smul,mulVec_smul,lfix]
  rfl

include H0 in
theorem compensated_t0 (z : Z) (v : RawIn m) :
    compensated m k D l H ((0,z),v)=(poweredIn m r v,0) := by
  unfold compensated inputFamily
  rw [H0,D.encode_coef,D.encode_cut]
  change ((Fin.lastCases
      (coef (D.e z) (D.encode z (powRad r (v (Fin.last m))) (fun i=>v i.castSucc)))
    (D.decode z (D.encode z (powRad r (v (Fin.last m))) (fun i=>v i.castSucc))
        (fun i=>v i.castSucc)),
    fun _ => (0:ℂ)•l z) : RawOut m k L) = _
  rw [D.encode_coef,D.decode_power]
  apply Prod.ext
  · rfl
  · funext i
    exact zero_smul ℂ (l z)

include H1 in
theorem compensated_t1 (z : Z) (v : RawIn m) :
    ∃ s:ℝ,0≤s ∧ (compensated m k D l H ((1,z),v)).1 (Fin.last m)=(s:ℂ) := by
  refine ⟨‖D.encode z (v (Fin.last m)) (fun i=>v i.castSucc)‖,norm_nonneg _,?_⟩
  unfold compensated inputFamily
  rw [H1]
  simp only [Fin.lastCases_last]
  rw [coef_smul,coef_self _ (D.e_unit z),mul_one]

/-- The product of the covering map `q` with the identities of `I` and of the raw inputs. -/
def coverMap : C((I×Z)×RawIn m,(I×B)×RawIn m) :=
  ((ContinuousMap.id I).prodMap q).prodMap (ContinuousMap.id _)

include hq in
theorem coverMap_quotient : IsQuotientMap (coverMap m q) :=
  ((IsOpenQuotientMap.id.prodMap hq).prodMap IsOpenQuotientMap.id).isQuotientMap

include hqfib he hT hA Hodd lodd in
theorem compensated_factors : Function.FactorsThrough (compensated m k D l H) (coverMap m q) := by
  rintro ⟨⟨t,z⟩,v⟩ ⟨⟨s,z'⟩,w⟩ hh
  have ht : t=s := congrArg (fun p : (I×B)×RawIn m=>p.1.1) hh
  have hv : v=w := congrArg (fun p : (I×B)×RawIn m=>p.2) hh
  have hz : q z=q z' := congrArg (fun p : (I×B)×RawIn m=>p.1.2) hh
  subst s
  subst w
  rcases hqfib z z' hz with rfl|rfl
  · rfl
  · exact (compensated_even m k τ D he hT hA l lodd H Hodd t z v).symm

/-- The raw family over the base obtained by descending `compensated` along the covering map. -/
def compensatedDescended : RawFamily (B:=B) (L:=L) m k :=
  (coverMap_quotient m q hq).lift ⟨compensated m k D l H,compensated_cont m k D l H⟩
    (compensated_factors m k q τ hqfib D he hT hA l lodd H Hodd)

theorem compensatedDescended_spec (t:I) (z:Z) (v:RawIn m) :
    compensatedDescended m k q τ hq hqfib D he hT hA l lodd H Hodd ((t,q z),v) =
      compensated m k D l H ((t,z),v) :=
  DFunLike.congr_fun ((coverMap_quotient m q hq).lift_comp
    (⟨compensated m k D l H,compensated_cont m k D l H⟩ : C(_, _))
    (compensated_factors m k q τ hqfib D he hT hA l lodd H Hodd)) ((t,z),v)

variable [CompactSpace B] [T2Space B] [Nonempty B]

include hP hq hqfib he hT hA lunit lodd lfix Hzero Hodd H0 H1 in
theorem no_sphere_family (hne : (2:K B)^r*(1-P.toK)^k≠0) : False := by
  let R := compensatedDescended m k q τ hq hqfib D he hT hA l lodd H Hodd
  have hR : ∀ a,R a=0↔a.2=0 := by
    rintro ⟨⟨t,b⟩,v⟩
    obtain ⟨z,rfl⟩ := hq.surjective b
    change compensatedDescended m k q τ hq hqfib D he hT hA l lodd H Hodd ((t,q z),v)=0↔v=0
    rw [compensatedDescended_spec]
    exact compensated_zero m k D l lunit H Hzero _
  have hline : ∀ a i,P a.1.2 *ᵥ ofLp ((R a).2 i)=ofLp ((R a).2 i) := by
    rintro ⟨⟨t,b⟩,v⟩ i
    obtain ⟨z,rfl⟩ := hq.surjective b
    change P (q z) *ᵥ ofLp
        ((compensatedDescended m k q τ hq hqfib D he hT hA l lodd H Hodd ((t,q z),v)).2 i)=_
    rw [compensatedDescended_spec]
    exact compensated_line P m k q D l lfix H ((t,z),v) i
  have h0 : ∀ b v,R ((0,b),v)=(poweredIn m r v,0) := by
    intro b v
    obtain ⟨z,rfl⟩ := hq.surjective b
    change compensatedDescended m k q τ hq hqfib D he hT hA l lodd H Hodd ((0,q z),v)=_
    rw [compensatedDescended_spec]
    exact compensated_t0 m k r D l H H0 z v
  have h1 : ∀ b v,∃ s:ℝ,0≤s ∧ (R ((1,b),v)).1 (Fin.last m)=(s:ℂ) := by
    intro b v
    obtain ⟨z,rfl⟩ := hq.surjective b
    change ∃ s:ℝ,0≤s ∧ (compensatedDescended m k q τ hq hqfib D he hT hA l lodd H Hodd
        ((1,q z),v)).1 (Fin.last m)=(s:ℂ)
    simp only [compensatedDescended_spec]
    exact compensated_t1 m k D l H H1 z v
  exact no_raw_family P hP m k r R hR hline h0 h1 hne

end Cover
end TopComb.Hedetniemi.KU
noncomputable section
namespace TopComb.Hedetniemi.KU
open KTheory Matrix WithLp Metric Topology
open scoped Kronecker unitInterval

/-- The real projective space `ℝP^{2h+1}`. -/
abbrev BaseRP (h:ℕ) := TauCeti.RealProjectiveSpace (2*h+1)
/-- The sphere `S^{2h+1}` covering `ℝP^{2h+1}`. -/
abbrev RPAbove (h:ℕ) := sphere (0:EuclideanSpace ℝ (Fin (2*h+1+1))) 1
/-- The complex coordinate space `ℂ^{h+1}`. -/
abbrev FrameE (h:ℕ) := EuclideanSpace ℂ (Fin (h+1))
/-- The dimension `(2h + 2)(h + 1)` of the target of the frame on `S^{2h+1}`. -/
abbrev FrameM (h:ℕ) := (2*h+1+1)*(h+1)

/-- The quotient map `S^{2h+1} → ℝP^{2h+1}`. -/
def rpQ (h : ℕ) : C(RPAbove h,BaseRP h) :=
  ⟨TauCeti.RealProjectiveSpace.mk (2*h+1),
    (TauCeti.RealProjectiveSpace.isCoveringMap_mk (2*h+1)).continuous⟩

theorem rpQ_fib (h : ℕ) (z z' : RPAbove h) (he : rpQ h z = rpQ h z') :
    z'=z ∨ z'=-z := by
  exact (TauCeti.RealProjectiveSpace.mk_eq_mk_iff (2*h+1) z' z).mp he.symm

theorem rpQ_open (h : ℕ) : IsOpenQuotientMap (rpQ h) := by
  let n := 2*h+1
  exact ⟨TauCeti.RealProjectiveSpace.mk_surjective n,
    (rpQ h).continuous,
    (TauCeti.RealProjectiveSpace.isCoveringMap_mk n).isOpenMap⟩

/-- The unit vector of `ℂ^{h+1}` given by the coordinates of a point of `S^{2h+1}`. -/
def rpE (h : ℕ) : C(RPAbove h,FrameE h) :=
  ⟨fun z => realToComplex h z.val,(realToComplex h).continuous.comp continuous_subtype_val⟩

theorem rpE_unit (h : ℕ) (z : RPAbove h) : ‖rpE h z‖=1 := by
  change ‖realToComplex h z.val‖=1
  rw [LinearIsometryEquiv.norm_map,norm_eq_of_mem_sphere z]

theorem rpE_odd (h : ℕ) (z : RPAbove h) : rpE h (-z) = -rpE h z := by
  change realToComplex h (-z.val) = -realToComplex h z.val
  rw [map_neg]

/-- The linear map `v ↦ z ⊗ v` from `ℂ^{h+1}` to `ℂ^{(2h+2)(h+1)}`. -/
def rpT (h : ℕ) (z : RPAbove h) : FrameE h →ₗ[ℂ] (Fin (FrameM h)→ℂ) where
  toFun v := kronVec (complexifyVec z) (ofLp v)
  map_add' x y := by
    ext i
    simp [kronVec,mul_add]
  map_smul' a v := by
    ext i
    simp [kronVec]
    ring

/-- The left inverse of `rpT z`, contracting with the conjugate of `z`. -/
def rpA (h : ℕ) (z : RPAbove h) : (Fin (FrameM h)→ℂ) →ₗ[ℂ] FrameE h where
  toFun w := toLp 2 (fun j => ∑ i : Fin (2*h+1+1),
      star (complexifyVec z i)*w (finProdFinEquiv (i,j)))
  map_add' u v := by
    ext j
    simp [mul_add,Finset.sum_add_distrib]
  map_smul' a w := by
    ext j
    change (∑ i,star (complexifyVec z i)*(a*w (finProdFinEquiv (i,j)))) =
      a*(∑ i,star (complexifyVec z i)*w (finProdFinEquiv (i,j)))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem rpTA_leftInv (h : ℕ) (z : RPAbove h) (v : FrameE h) : rpA h z (rpT h z v)=v := by
  ext j
  change (∑ i,star (complexifyVec z i)*kronVec (complexifyVec z) (ofLp v)
      (finProdFinEquiv (i,j))) = v j
  simp only [kronVec_finProdFinEquiv,← mul_assoc]
  rw [← Finset.sum_mul]
  have hh := complexifyVec_dotProduct z
  rw [dotProduct_comm,dotProduct] at hh
  simp only [Pi.star_apply] at hh
  rw [hh,one_mul]

theorem rpT_cont (h : ℕ) : Continuous (fun p : RPAbove h×FrameE h => rpT h p.1 p.2) :=
  continuous_kronVec.comp (((continuous_complexifyVec (2*h+1)).comp continuous_fst).prodMk
    ((PiLp.continuous_ofLp 2 _).comp continuous_snd))

theorem rpA_cont (h : ℕ) : Continuous (fun p : RPAbove h×(Fin (FrameM h)→ℂ) => rpA h p.1 p.2) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro j
  apply continuous_finsetSum
  intro i _
  apply Continuous.mul
  · exact continuous_star.comp
      ((continuous_apply i).comp ((continuous_complexifyVec _).comp continuous_fst))
  · exact (continuous_apply _).comp continuous_snd

theorem rpT_odd (h : ℕ) (z : RPAbove h) : rpT h (-z) = -rpT h z := by
  ext v i
  change kronVec (complexifyVec (-z)) (ofLp v) i = -kronVec (complexifyVec z) (ofLp v) i
  rw [complexifyVec_neg]
  simp [kronVec]

theorem rpA_odd (h : ℕ) (z : RPAbove h) : rpA h (-z) = -rpA h z := by
  apply LinearMap.ext
  intro v
  ext j
  change (∑ i,star (complexifyVec (-z) i)*v (finProdFinEquiv (i,j))) =
    -(∑ i,star (complexifyVec z i)*v (finProdFinEquiv (i,j)))
  simp [complexifyVec_neg,Finset.sum_neg_distrib]

/-- The frame on `S^{2h+1}` given by `rpE`, `rpT` and `rpA`. -/
def rpFrame (h : ℕ) : Frame (RPAbove h) (FrameE h) (Fin (FrameM h)→ℂ) where
  e := rpE h
  T := rpT h
  A := rpA h
  e_unit := rpE_unit h
  contT := rpT_cont h
  contA := rpA_cont h
  leftInv := rpTA_leftInv h

/-- The complexification of a point of `S^{2h+1}` as a unit vector of `ℂ^{2h+2}`. -/
def rpL (h : ℕ) : C(RPAbove h,EuclideanSpace ℂ (Fin (2*h+1+1))) :=
  ⟨fun z => toLp 2 (complexifyVec z),(PiLp.continuous_toLp 2 _).comp (continuous_complexifyVec _)⟩

theorem rpL_unit (h : ℕ) (z : RPAbove h) : ‖rpL h z‖=1 :=
  norm_toLp_eq_one (complexifyVec_dotProduct z)
theorem rpL_odd (h : ℕ) (z : RPAbove h) : rpL h (-z)= -rpL h z := by
  ext i
  change complexifyVec (-z) i = -complexifyVec z i
  rw [complexifyVec_neg]
  rfl
theorem rpL_fix (h : ℕ) (z : RPAbove h) :
    rpLineC (2*h+1) (rpQ h z) *ᵥ ofLp (rpL h z)=ofLp (rpL h z) := by
  change rpLineC (2*h+1) (TauCeti.RealProjectiveSpace.mk _ z) *ᵥ complexifyVec z=complexifyVec z
  rw [rpLineC_mk]
  exact rankOne_mulVec_self (complexifyVec_dotProduct z)

end TopComb.Hedetniemi.KU

noncomputable section
namespace TopComb.Hedetniemi.KU
open KTheory Matrix WithLp Metric Topology
open scoped unitInterval

theorem no_rp_sphere_family (k r : ℕ) (hk:0<k)
    (H : SphereFamily (Z:=RPAbove (k+r)) (E:=FrameE (k+r)) k)
    (hodd : ∀ t z x,H ((t,-z),-x)= -H ((t,z),x))
    (hzero : ∀ t z x,H ((t,z),x)=0↔x=0)
    (h0 : ∀ z x,H ((0,z),x)=
      (powRad r (coef (rpE (k+r) z) x)•rpE (k+r) z+cut (rpE (k+r) z) x,0))
    (h1 : ∀ z x,H ((1,z),x)=((‖x‖:ℂ)•rpE (k+r) z,0)) : False := by
  let h := k+r
  exact no_sphere_family (rpLineC (2*h+1)) (rpLine_isLine h)
    (FrameM h) k r (rpQ h) Neg.neg (rpQ_open h) (rpQ_fib h) (rpFrame h)
    (rpE_odd h) (rpT_odd h) (rpA_odd h) (rpL h) (rpL_unit h) (rpL_odd h)
    (rpL_fix h) H hodd hzero h0 h1 (required_euler_nonzero k r hk)

end TopComb.Hedetniemi.KU
