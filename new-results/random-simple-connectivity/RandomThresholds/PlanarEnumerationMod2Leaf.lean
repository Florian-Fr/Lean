import RandomThresholds.PruningSimplicialPatch
import RandomThresholds.TopologyMod2Fill
import RandomThresholds.TopologyEulerBound

/-! Actual rational orientation chains for genuine capped leaf
spheres. Euler and boundary ranks produce a nonzero 2-cycle;
dual connectivity and degree ≤2 force every coefficient nonzero.
Pushing its actual oriented cell chain into the ambient label system
gives the exact cap-as-disk boundary identity. -/
namespace RandomThresholds
open Finset TriComplex
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace TriComplex
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]

theorem chiTwo_mod2_cycle [Nonempty V] (hc : X.GraphConnected) (hchi : X.chi=2) :
    ∃ z : F → (ZMod 2), z≠0 ∧ X.boundary2 z=0 := by
  classical
  let d₁ := X.boundary1 (K:=(ZMod 2))
  let d₂ := X.boundary2 (K:=(ZMod 2))
  have hr : d₂.range ≤ d₁.ker := by
    rintro y ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (X.boundary1_boundary2 x)
  have hm := Submodule.finrank_mono hr
  have h₁ := LinearMap.finrank_range_add_finrank_ker d₁
  have h₂ := LinearMap.finrank_range_add_finrank_ker d₂
  simp at h₁ h₂
  have hv := X.boundary1_rank_lower (K:=(ZMod 2)) hc
  unfold chi at hchi
  have hpos : 0<Module.finrank (ZMod 2) d₂.ker := by
    dsimp [d₁,d₂] at hm h₁ h₂ ⊢
    omega
  have hne : d₂.ker≠⊥ := by
    intro hz
    rw [hz,finrank_bot] at hpos
    omega
  by_contra hh
  apply hne
  apply bot_unique
  intro z hz
  have hz' : z=0 := by
    by_contra hz0
    exact hh ⟨z,hz0,hz⟩
  simp [hz']

theorem mod2_cycle_adjacent_nonzero (hd : ∀ e, X.degree e≤2)
    {z : F→(ZMod 2)} (hz : X.boundary2 z=0) {f g : F} (hfg : X.FaceAdj f g) :
    z f=0 ↔ z g=0 := by
  by_cases heq : f=g
  · subst g; rfl
  obtain ⟨e,hf,hg⟩ := hfg
  letI : DecidablePred (fun f : F => X.incident e f) := Classical.decPred _
  have H : ∀ (a b : F), a≠b → X.incident e a → X.incident e b → z a=0 → z b=0 := by
    intro a b hab ha hb hza
    have hset : univ.filter (fun f : F => X.incident e f) = {a,b} := by
      apply (Finset.eq_of_subset_of_card_le (s:={a,b}) ?_ ?_).symm
      · intro t ht
        simp only [mem_insert,mem_singleton] at ht
        rcases ht with rfl|rfl <;> simp [ha,hb]
      · rw [card_pair hab]
        exact hd e
    have hrow := congrFun hz e
    change (∑ f : F,z f • X.faceChain (K:=(ZMod 2)) f) e=0 at hrow
    rw [Finset.sum_apply] at hrow
    simp only [Pi.smul_apply,smul_eq_mul] at hrow
    have hsum : ∑ f : F, z f*X.faceChain (K:=(ZMod 2)) f e =
        ∑ f∈univ.filter (fun f=>X.incident e f), z f*X.faceChain (K:=(ZMod 2)) f e := by
      symm
      apply sum_subset (filter_subset _ _)
      intro f _ h
      have hn : ¬X.incident e f := by simpa using h
      rw [(X.faceChain_apply_eq_zero_iff f e).mpr hn,mul_zero]
    rw [hsum,hset,sum_pair hab,hza,zero_mul,zero_add] at hrow
    exact (mul_eq_zero.mp hrow).resolve_right
      (fun h => ((X.faceChain_apply_eq_zero_iff b e).mp h) hb)
  exact ⟨H f g heq hf hg,H g f (Ne.symm heq) hg hf⟩

theorem mod2_cycle_every_nonzero (hd : ∀ e, X.degree e≤2) (hc : X.DualConnected)
    {z : F→(ZMod 2)} (hz : X.boundary2 z=0) (hne : z≠0) (f : F) : z f≠0 := by
  have H (g : F) : z f=0 ↔ z g=0 := by
    have h := hc.2 f g
    induction h with
    | rel _ _ h => exact X.mod2_cycle_adjacent_nonzero hd hz h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  intro hf
  apply hne
  funext g
  exact (H g).mp hf

namespace CellMap
variable {W D H : Type} [DecidableEq W] [DecidableEq D] [DecidableEq H]
variable {X} {Y : TriComplex W D H}
variable [Fintype W] [Fintype D] [Fintype H]
variable (g : X.CellMap Y)

/-- Literal push-forward of oriented edge chains, summing possible
coincident original edge labels. -/
def pushMod2Edge : (E→(ZMod 2)) →ₗ[(ZMod 2)] (D→(ZMod 2)) where
  toFun x d := ∑ e : E, if g.edge e=d then x e else 0
  map_add' x y := by
    funext d
    simp only [Pi.add_apply,ite_add_zero,Finset.sum_add_distrib]
  map_smul' k x := by
    funext d
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [mul_sum]
    apply sum_congr rfl
    intro e he
    split <;> simp_all

theorem pushMod2Edge_single (e : E) (x : (ZMod 2)) :
    g.pushMod2Edge (Pi.single e x) = Pi.single (g.edge e) x := by
  funext d
  change (∑ t : E, if g.edge t=d then Pi.single e x t else 0)= (Pi.single (g.edge e) x : D→(ZMod 2)) d
  rw [sum_eq_single e]
  · by_cases h : g.edge e=d
    · simp [h]
    · simp [h,Ne.symm h]
  · intro t ht hte
    simp [hte]
  · simp

theorem pushMod2Edge_dartChain (d : Dart E) :
    g.pushMod2Edge (X.dartChain (K:=(ZMod 2)) d) = Y.dartChain (K:=(ZMod 2)) (g.dart d) := by
  unfold dartChain
  cases h : d.2 <;> simp [h,CellMap.dart,g.pushMod2Edge_single]

theorem pushMod2Edge_faceChain (f : F) :
    g.pushMod2Edge (X.faceChain (K:=(ZMod 2)) f) = Y.faceChain (K:=(ZMod 2)) (g.face f) := by
  unfold faceChain
  rw [map_sum]
  apply sum_congr rfl
  intro i hi
  rw [g.pushMod2Edge_dartChain]
  congr 1
  exact (g.boundary_comm f i).symm

theorem push_mod2_orientation_cycle {z : F→(ZMod 2)} (hz : X.boundary2 z=0) :
    ∑ f : F,z f • Y.faceChain (K:=(ZMod 2)) (g.face f)=0 := by
  have h := congrArg g.pushMod2Edge hz
  change g.pushMod2Edge (∑ f : F,z f • X.faceChain (K:=(ZMod 2)) f)=g.pushMod2Edge 0 at h
  rw [map_sum,map_zero] at h
  simpa only [map_smul,pushMod2Edge_faceChain] using h
end CellMap
end TriComplex

namespace Pruning
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (P : CappedPatch X)

/-- The actual sum of mapped faces of every capped sphere is a mod-two
cycle, by the Euler rank inequality and propagation of nonzero entries. -/
theorem CappedPatch.mod2_cycle :
    ∑ f : P.F', X.faceChain (K:=ZMod 2) (P.g.face f)=0 := by
  classical
  letI : Nonempty P.V' := ⟨P.Z.start (P.Z.boundary P.cap 0)⟩
  obtain ⟨z,hz0,hz⟩ := P.Z.chiTwo_mod2_cycle P.graphConnected P.chiTwo
  have hnz := P.Z.mod2_cycle_every_nonzero P.degreeTwo P.dualConnected hz hz0
  have he (f) : z f=1 := TriComplex.mod2_nonzero_one _ (hnz f)
  have hh := P.g.push_mod2_orientation_cycle hz
  simpa only [he,one_smul] using hh

/-- A minimum mod-two support cannot contain all noncap faces of an
injectively labelled capped sphere with at least three faces. Toggling
the actual mapped sphere is a genuine smaller mod-two filling. -/
theorem CappedPatch.minimum_mod2_no_leaf (z : E→ZMod 2) (x : F→ZMod 2)
    (hmin : X.IsMinimumMod2Fill z x)
    (hi : Function.Injective P.g.face)
    (hcard : 3≤Fintype.card P.F')
    (hold : ∀ f≠P.cap,x (P.g.face f)≠0) : False := by
  classical
  let A : Finset F := univ.image P.g.face
  let B : Finset F := A.erase (P.g.face P.cap)
  let S : Finset F := univ.filter (fun f => x f≠0)
  let y : F→ZMod 2 := fun f=>x f + if f∈A then 1 else 0
  have hcy : X.boundary2 (fun f=>if f∈A then (1:ZMod 2) else 0)=0 := by
    change ∑ f : F, (if f∈A then (1:ZMod 2) else 0) • X.faceChain f=0
    simp only [ite_smul,one_smul,zero_smul]
    rw [← sum_filter]
    have hsum : ∑ f∈A, X.faceChain (K:=ZMod 2) f=0 := by
      unfold A
      rw [sum_image (fun a _ b _ h=>hi h)]
      exact P.mod2_cycle X
    simpa using hsum
  have hy : X.boundary2 y=z := by
    change X.boundary2 (x + (fun f=>if f∈A then (1:ZMod 2) else 0))=_
    rw [map_add,hmin.1,hcy,add_zero]
  have hBS : B⊆S := by
    intro f hf
    obtain ⟨hn,hA⟩:=mem_erase.mp hf
    obtain ⟨u,_,rfl⟩:=mem_image.mp hA
    exact mem_filter.mpr ⟨mem_univ _,hold u (fun h=>hn (congrArg P.g.face h))⟩
  have hBcard : B.card+1=Fintype.card P.F' := by
    have hA : P.g.face P.cap∈A := mem_image_of_mem _ (mem_univ _)
    rw [card_erase_of_mem hA,card_image_of_injective _ hi,card_univ]
    omega
  have hsub : univ.filter (fun f => y f≠0)⊆insert (P.g.face P.cap) (S\B) := by
    intro f hf
    have hne := (mem_filter.mp hf).2
    by_cases hc : f=P.g.face P.cap
    · exact mem_insert.mpr (Or.inl hc)
    · apply mem_insert_of_mem
      by_cases hA : f∈A
      · have hb := mem_erase.mpr ⟨hc,hA⟩
        have hx := TriComplex.mod2_nonzero_one _ ((mem_filter.mp (hBS hb)).2)
        exact False.elim (hne (by simp [y,hA,hx]; decide))
      · exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,by simpa [y,hA] using hne⟩,
          fun h=>hA (mem_erase.mp h).2⟩
  have hc := (card_le_card hsub).trans (card_insert_le _ _)
  rw [card_sdiff_of_subset hBS] at hc
  have hmin' := hmin.2 y hy
  change S.card≤_ at hmin'
  have hle := card_le_card hBS
  omega

#print axioms CappedPatch.mod2_cycle
#print axioms CappedPatch.minimum_mod2_no_leaf
end Pruning
end
end RandomThresholds
