module

public import TopComb.BorelDiagonal.Periodic.Columns

/-!
# Local homology and local cohomology of a face family

For a face `S` of a face family `T`, the local chains are the chains on faces of `T` containing `S`,
with the boundary that deletes vertices outside `S` (`localBd`). `LocalHomology T d` says that below
degree `d` every local cycle bounds and that in degree `d` every local cycle is a multiple of the
local top cycle. Its dual for cochains of a single face variable is `LocalCohomology T d`: below the
top degree every local cocycle is a coboundary, and in the top degree this holds when the trace over
the facets vanishes.

*  `TopComb.BorelDiagonal.localCohomology_of_homology`: local homology implies local cohomology;
*  `TopComb.BorelDiagonal.oneTrace_delta_zero`: if every ridge lies in an even number of facets, the
  trace of a coboundary vanishes;
*  `TopComb.BorelDiagonal.factor_linear`: a linear functional vanishing on the kernel of a linear
  map factors through that map.
-/

@[expose] public section

noncomputable section
open Finset Finsupp
open scoped BigOperators Classical

namespace TopComb.BorelDiagonal
section LocalDual

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The coboundary of a cochain of a single face variable. -/
def oneDelta (f : Finset V → F) : Finset V → F := fun s=>∑ x ∈ s, f (s.erase x)

/-- The evaluation of a cochain of a single face variable on chains. -/
def oneEval (f : Finset V → F) : Chains V →ₗ[F] F :=
  Finsupp.linearCombination F f

omit [DecidableEq V] [Fintype V] in
theorem oneEval_e (f : Finset V → F) (s : Finset V) : oneEval f (e s)=f s := by
  simp [oneEval,e]

/-- A face of `T` with `n` vertices containing `S`. -/
def LocalFace (T : Set (Finset V)) (S : Finset V) (n : ℕ) (s : Finset V) : Prop :=
  s∈T ∧ S⊆s ∧ s.card=n

/-- The projection of chains onto the local faces of `T` at `S` with `n` vertices. -/
def localProj (T : Set (Finset V)) (S : Finset V) (n : ℕ) :
    Chains V →ₗ[F] Chains V :=
  Finsupp.linearCombination F (fun s => if LocalFace T S n s then e s else 0)

omit [DecidableEq V] [Fintype V] in
theorem localProj_e (T : Set (Finset V)) (S : Finset V) (n : ℕ) (s : Finset V) :
    localProj T S n (e s) = if LocalFace T S n s then e s else 0 := by
  simp [localProj,e]

/-- The local boundary at `S`: the boundary followed by projection onto the local faces. -/
def localBd (T : Set (Finset V)) (S : Finset V) (n : ℕ) :
    Chains V →ₗ[F] Chains V :=
  (localProj T S n).comp (chainBd.comp (localProj T S (n+1)))

/-- A chain supported on the local faces of `T` at `S` with `n` vertices. -/
def LocalSupported (T : Set (Finset V)) (S : Finset V) (n : ℕ) (z : Chains V) : Prop :=
  ∀ s ∈ z.support, LocalFace T S n s

omit [Fintype V] in
theorem localProj_apply (T : Set (Finset V)) (S : Finset V) (n : ℕ) (z : Chains V)
    (s : Finset V) :
    localProj T S n z s = if LocalFace T S n s then z s else 0 := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add,Finsupp.add_apply,hx,hy,Finsupp.add_apply]
    split <;> simp
  | single t a =>
    by_cases h : t=s
    · subst t
      simp [localProj,e]
      split <;> simp
    · simp [localProj,e,h]
      split <;> simp [h]

omit [Fintype V] in
theorem localProj_supported (T : Set (Finset V)) (S : Finset V) (n : ℕ) (z : Chains V) :
    LocalSupported T S n (localProj T S n z) := by
  intro s hs
  have h := Finsupp.mem_support_iff.mp hs
  rw [localProj_apply] at h
  by_contra he
  exact h (ite_eq_right he)

omit [Fintype V] in
theorem localProj_eq {T : Set (Finset V)} {S : Finset V} {n : ℕ} {z : Chains V}
    (hz : LocalSupported T S n z) : localProj T S n z=z := by
  ext s
  rw [localProj_apply]
  by_cases h : LocalFace T S n s
  · simp [h]
  · simp [h,show z s=0 from Finsupp.notMem_support_iff.mp (fun hs=>h (hz s hs))]

omit [Fintype V] in
theorem localProj_idem (T : Set (Finset V)) (S : Finset V) (n : ℕ) (z : Chains V) :
    localProj T S n (localProj T S n z)=localProj T S n z :=
  localProj_eq (localProj_supported T S n z)

/-- The sum of the local facets of `T` at `S`. -/
def localTopCycle (T : Set (Finset V)) (S : Finset V) (d : ℕ) : Chains V :=
  ∑ s ∈ univ.powerset.filter (LocalFace T S (d+1)), e s

/-- The sum of the values of a cochain of a single face variable on the facets of `T`. -/
def oneTrace (T : Set (Finset V)) (d : ℕ) (f : Finset V → F) : F :=
  ∑ s ∈ univ.powerset.filter (fun s => s∈T ∧ s.card=d+1), f s

/-- The actual local homology condition for the shifted augmented link:
below d every relative cycle bounds, and in degree d all cycles are
multiples of its top fundamental cycle. S may be a nonface (zero complex).
The boundary deletes vertices of S to zero, exactly as the relative
cochain support convention requires. -/
def LocalHomology (T : Set (Finset V)) (d : ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty →
    (∀ q < d, ∀ z, LocalSupported T S (q+1) z → localBd T S q z=0 →
      ∃ y, LocalSupported T S (q+2) y ∧ localBd T S (q+1) y=z) ∧
    (∀ z, LocalSupported T S (d+1) z → localBd T S d z=0 →
      ∃ a : F, z=a • localTopCycle T S d)

/-- A cochain of a single face variable supported on faces containing `S`. -/
def OneSupport (S : Finset V) (f : Finset V → F) : Prop :=
  ∀ s, ¬S⊆s → f s=0

/-- A cochain of a single face variable supported on faces of `T` with `q + 1` vertices. -/
def OneDegree (T : Set (Finset V)) (q : ℕ) (f : Finset V → F) : Prop :=
  ∀ s∈T, s.card≠q+1 → f s=0

/-- A cochain of a single face variable whose coboundary vanishes on `T`. -/
def OneClosed (T : Set (Finset V)) (f : Finset V → F) : Prop :=
  ∀ s∈T, oneDelta f s=0

omit [Fintype V] in
theorem eval_localProj_boundary (T : Set (Finset V)) (hT : ClosedFaces T)
    (S : Finset V) (n : ℕ) (f : Finset V → F)
    (hf : OneSupport S f)
    (s : Finset V) (hs : LocalFace T S (n+1) s) :
    oneEval f (localBd T S n (e s))=oneDelta f s := by
  unfold localBd
  simp only [LinearMap.comp_apply]
  rw [localProj_e,ite_eq_left hs,chainBd_e,map_sum,map_sum]
  unfold oneDelta
  apply sum_congr rfl
  intro x hx
  have hT' : s.erase x ∈ T := hT s hs.1 _ (erase_subset _ _)
  have hc' : (s.erase x).card=n := by
    rw [card_erase_of_mem hx,hs.2.2]
    omega
  rw [localProj_e]
  by_cases h : S⊆s.erase x
  · rw [ite_eq_left ⟨hT',h,hc'⟩,oneEval_e]
  · rw [ite_eq_right (show ¬LocalFace T S n (s.erase x) from fun h'=>h h'.2.1),
      map_zero,hf _ h]

omit [Fintype V] in
theorem eval_localBd (T : Set (Finset V)) (hT : ClosedFaces T)
    (S : Finset V) (n : ℕ) (f : Finset V → F)
    (hf : OneSupport S f)
    (z : Chains V) (hz : LocalSupported T S (n+1) z) :
    oneEval f (localBd T S n z)=oneEval (oneDelta f) z := by
  classical
  have hsum : z=(∑ t ∈ z.support, z t • e t) := by
    conv_lhs => rw [← Finsupp.sum_single z]
    unfold Finsupp.sum
    apply sum_congr rfl
    intro t ht
    simp [e]
  calc
    _ = oneEval f (localBd T S n (∑ t ∈ z.support, z t • e t)) := by rw [← hsum]
    _ = ∑ t ∈ z.support, z t * oneEval (oneDelta f) (e t) := by
      simp only [map_sum,map_smul,smul_eq_mul]
      apply sum_congr rfl
      intro t ht
      rw [eval_localProj_boundary T hT S n f hf t (hz t ht),oneEval_e]
    _ = oneEval (oneDelta f) (∑ t ∈ z.support, z t • e t) := by simp [map_sum,map_smul]
    _ = _ := by rw [← hsum]

omit [DecidableEq V] [Fintype V] in
theorem eval_of_zero_on_support (f : Finset V → F) (z : Chains V)
    (hf : ∀ s∈z.support, f s=0) : oneEval f z=0 := by
  have hsum : z=(∑ t ∈ z.support, z t • e t) := by
    conv_lhs => rw [← Finsupp.sum_single z]
    unfold Finsupp.sum
    apply sum_congr rfl
    intro t ht
    simp [e]
  rw [hsum,map_sum]
  apply sum_eq_zero
  intro s hs
  rw [map_smul,oneEval_e,hf s hs,smul_zero]

theorem eval_topCycle (T : Set (Finset V)) (S : Finset V) (d : ℕ)
    (f : Finset V → F) (hf : OneSupport S f) :
    oneEval f (localTopCycle T S d)=oneTrace T d f := by
  unfold localTopCycle oneTrace
  rw [map_sum]
  simp only [oneEval_e,sum_filter]
  apply sum_congr rfl
  intro s hs
  by_cases h : S⊆s
  · simp [LocalFace,h]
  · simp [LocalFace,h,hf s h]

omit [DecidableEq V] [Fintype V] in
/-- Standard elementary linear factorization through a map with the
appropriate kernel inclusion (using extension of a linear functional
from its range). -/
theorem factor_linear {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module F A] [Module F B] (D : A →ₗ[F] B) (L : A →ₗ[F] F)
    (h : ∀ x, D x=0 → L x=0) : ∃ g : B →ₗ[F] F, ∀ x, g (D x)=L x := by
  classical
  let pre : D.range → A := fun y=>Classical.choose y.property
  have hp (y : D.range) : D (pre y)=y := Classical.choose_spec y.property
  have he (x z : A) (he' : D x=D z) : L x=L z := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact h _ (by rw [map_sub,he',sub_self])
  let l : D.range →ₗ[F] F := {
    toFun := fun y=>L (pre y)
    map_add' := by
      intro x y
      change L (pre (x+y))=L (pre x)+L (pre y)
      rw [← map_add]
      exact he _ _ (by rw [hp,map_add,hp,hp]; rfl)
    map_smul' := by
      intro r x
      change L (pre (r • x))=r • L (pre x)
      rw [← map_smul]
      exact he _ _ (by rw [hp,map_smul,hp]; rfl) }
  obtain ⟨g,hg⟩ := LinearMap.exists_extend l
  refine ⟨g,?_⟩
  intro x
  let y : D.range := ⟨D x,⟨x,rfl⟩⟩
  have hgy := LinearMap.congr_fun hg y
  change g (D x)=L (pre y) at hgy
  exact hgy.trans (he _ _ (hp y))

/-- The exact local single-factor cochain property, phrased without
cohomology quotient choices. Top degree has trace as the only possible
obstruction. -/
def LocalCohomology (T : Set (Finset V)) (d : ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty → ∀ q ≤ d, ∀ f : Finset V → F,
    OneSupport S f → OneDegree T q f → OneClosed T f →
    (q<d ∨ oneTrace T d f=0) →
    if q=0 then ∀ s∈T, f s=0
    else ∃ g, OneSupport S g ∧ OneDegree T (q-1) g ∧
      ∀ s∈T, oneDelta g s=f s

theorem localCohomology_of_homology (T : Set (Finset V)) (d : ℕ)
    (hT : ClosedFaces T) (hh : LocalHomology T d) :
    LocalCohomology T d := by
  classical
  intro S hS q hq f hf hD hC htr
  let D := localBd T S q
  let L := (oneEval f).comp (localProj T S (q+1))
  have hker : ∀ z, D z=0 → L z=0 := by
    intro x hx
    let z := localProj T S (q+1) x
    have hz : LocalSupported T S (q+1) z := localProj_supported T S (q+1) x
    have hb : localBd T S q z=0 := by
      unfold localBd
      change localProj T S q (chainBd (localProj T S (q+1) z))=0
      rw [localProj_eq hz]
      exact hx
    change oneEval f z=0
    by_cases hlt : q<d
    · obtain ⟨y,hy,hyb⟩ := (hh S hS).1 q hlt z hz hb
      rw [← hyb,eval_localBd T hT S (q+1) f hf y hy]
      exact eval_of_zero_on_support _ _ (fun s hs=>hC s (hy s hs).1)
    · have he : q=d := by omega
      subst q
      obtain ⟨a,ha⟩ := (hh S hS).2 z hz hb
      rw [ha,map_smul,eval_topCycle T S d f hf]
      have hzero : oneTrace T d f=0 := htr.resolve_left (by omega)
      rw [hzero,smul_zero]
  obtain ⟨g,hg⟩ := factor_linear D L hker
  split
  · rename_i hq0
    intro s hs
    by_cases hss : S⊆s
    · by_cases hsc : s.card=q+1
      · have hlocal : LocalFace T S (q+1) s := ⟨hs,hss,hsc⟩
        have h := hg (e s)
        change g (localBd T S q (e s)) = oneEval f (localProj T S (q+1) (e s)) at h
        rw [localProj_e,ite_eq_left hlocal,oneEval_e] at h
        have hz : localBd T S q (e s)=0 := by
          unfold localBd
          simp only [LinearMap.comp_apply,localProj_e,ite_eq_left hlocal,chainBd_e,map_sum]
          apply sum_eq_zero
          intro a ha
          apply ite_eq_right
          intro he
          have hcard := card_le_card he.2.1
          have hpos := card_pos.mpr hS
          rw [he.2.2] at hcard
          omega
        rw [hz,map_zero] at h
        exact h.symm
      · exact hD s hs hsc
    · exact hf s hss
  · rename_i hqn
    let g' : Finset V → F := fun s => if LocalFace T S q s then g (e s) else 0
    refine ⟨g',?_,?_,?_⟩
    · intro s h
      unfold g'
      split
      · rename_i he
        exact (h he.2.1).elim
      · rfl
    · intro s hs hcard
      unfold g'
      split
      · rename_i he
        have hq' := he.2.2
        omega
      · rfl
    · intro s hs
      by_cases hlocal : LocalFace T S (q+1) s
      · have h := hg (e s)
        change g (localBd T S q (e s))=oneEval f (localProj T S (q+1) (e s)) at h
        unfold localBd at h
        simp only [LinearMap.comp_apply,localProj_e,ite_eq_left hlocal,chainBd_e,map_sum,oneEval_e]
            at h
        rw [← h]
        unfold oneDelta
        apply sum_congr rfl
        intro a ha
        unfold g'
        split <;> simp
      · have hz : f s=0 := by
          by_cases hss : S⊆s
          · exact hD s hs (fun hcard=>hlocal ⟨hs,hss,hcard⟩)
          · exact hf s hss
        rw [hz]
        unfold oneDelta
        apply sum_eq_zero
        intro a ha
        unfold g'
        split
        · rename_i he
          apply False.elim
          exact hlocal ⟨hs,he.2.1.trans (erase_subset _ _),by
            have hcard := card_erase_of_mem ha
            have hp := card_pos.mpr ⟨a,ha⟩
            rw [he.2.2] at hcard
            omega⟩
        · rfl

theorem oneTrace_delta_zero (T : Set (Finset V)) (d : ℕ)
    (h : EvenRidges T d) (f : Finset V → F) : oneTrace T d (oneDelta f)=0 := by
  classical
  let A := univ.powerset.filter (fun s : Finset V => s∈T ∧ s.card=d+1)
  let B := univ.powerset.filter (fun s : Finset V => s.card=d)
  let P := A.sigma (fun τ => τ)
  let Q := B.sigma (fun S => (univ \ S).filter (fun a => insert a S∈T))
  have hP : oneTrace T d (oneDelta f)=∑ p∈P, f (p.1.erase p.2) := by
    unfold oneTrace oneDelta P A
    rw [Finset.sum_sigma]
  have hQ : (∑ p∈P, f (p.1.erase p.2)) = ∑ p∈Q, f p.1 := by
    refine sum_nbij' (fun p=>⟨p.1.erase p.2,p.2⟩) (fun p=>⟨insert p.2 p.1,p.2⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp₁,hp₂⟩ := mem_sigma.mp hp
      have ht := (mem_filter.mp hp₁).2
      apply mem_sigma.mpr
      refine ⟨?_,?_⟩
      · simp [B,card_erase_of_mem hp₂,ht.2]
      · simp [insert_erase hp₂,ht.1]
    · intro p hp
      obtain ⟨hp₁,hp₂⟩ := mem_sigma.mp hp
      have hs := (mem_filter.mp hp₁).2
      have ha := mem_filter.mp hp₂
      have ha' := (mem_sdiff.mp ha.1).2
      exact mem_sigma.mpr ⟨by simp [A,ha.2,card_insert_of_notMem ha',hs],mem_insert_self _ _⟩
    · intro p hp
      have hp₂ := (mem_sigma.mp hp).2
      cases p
      simp [insert_erase hp₂]
    · intro p hp
      have ha' := (mem_sdiff.mp (mem_filter.mp (mem_sigma.mp hp).2).1).2
      cases p
      simp [erase_insert ha']
    · intro p hp
      rfl
  rw [hP,hQ]
  unfold Q
  rw [Finset.sum_sigma]
  apply sum_eq_zero
  intro S hS
  have hS' := (mem_filter.mp hS).2
  have he := h S hS'
  have he' : (∑ a ∈ (univ \ S).filter (fun a=>insert a S∈T), (1 : F))=0 := by
    simpa [sum_filter] using he
  calc
    (∑ a ∈ (univ \ S).filter (fun a=>insert a S∈T), f S)=
        (∑ a ∈ (univ \ S).filter (fun a=>insert a S∈T), (1 : F)) * f S := by
      rw [Finset.sum_mul]
      simp
    _ = 0 := by rw [he',zero_mul]

end LocalDual

end TopComb.BorelDiagonal
