import OMAStatements.S_itp_broadcast_channel
open scoped BigOperators
open OMA.S_itp_broadcast_channel
open Real (log negMulLog)
namespace M
abbrev G:=ℝ
abbrev O:=Fin 3
abbrev I:=Fin 2
abbrev E:=Fin 4
abbrev J:=Nat.add
abbrev H:=Nat.mul
abbrev _S:=Nat.sub
abbrev _D:=Nat.div
abbrev _L:=Nat.ble
abbrev _E:=Nat.beq
abbrev FT:=Fintype
abbrev _a1 {a b:Bool} (h:(a&&b)=true):a=true:=((Bool.and_eq_true a b).mp h).1
abbrev _a2 {a b:Bool} (h:(a&&b)=true):b=true:=((Bool.and_eq_true a b).mp h).2
lemma _er (n:Nat):_E n n=true:=Nat.beq_refl n
abbrev _sc {ι β:Type*} [AddCommMonoid β] {s₁ s₂:Finset ι} {f g:ι->β} (h1:s₁=s₂) (h2:∀x∈s₂,f x=g x):=Finset.sum_congr h1 h2
abbrev _sr {ι β:Type*} [AddCommMonoid β] {s:Finset ι} {f g:ι->β} (h:∀x∈s,f x=g x):=Finset.sum_congr rfl h
abbrev _sz {ι β:Type*} [AddCommMonoid β] {s:Finset ι} {f:ι->β} (h:∀x∈s,f x=0):=Finset.sum_eq_zero h
abbrev _ss {ι β:Type*} [AddCommMonoid β] {s:Finset ι} {f:ι->β} (a:ι) (h1:∀b∈s,b≠a->f b=0) (h2:a∉s->f a=0):=Finset.sum_eq_single a h1 h2
lemma _sp {α β γ:Type*} [FT α] [FT β] [AddCommMonoid γ] (f:α×β->γ):∑x:α×β,f x=∑a,∑b,f (a,b):=Fintype.sum_prod_type f
abbrev _mu {α:Type*} [FT α] (a:α):=Finset.mem_univ a
abbrev _nu {α:Type*} [FT α] {P:Prop} {a:α} (h:a∉Finset.univ):P:=absurd (Finset.mem_univ a) h
abbrev _ml {a b c:G} (h:b≤c) (ha:0≤a):=mul_le_mul_of_nonneg_left h ha
abbrev _mr {a b c:G} (h:a≤b) (hc:0≤c):=mul_le_mul_of_nonneg_right h hc
abbrev _dl {a b c:G} (h:a≤b) (hc:0≤c):=div_le_div_of_nonneg_right h hc
abbrev _ms {ι:Type*} (s:Finset ι) (f:ι->G) (a:G):=Finset.mul_sum s f a
abbrev _sm {ι:Type*} (s:Finset ι) (f:ι->G) (a:G):=Finset.sum_mul s f a
abbrev _sd {ι:Type*} (s:Finset ι) (f:ι->G) (a:G):=Finset.sum_div s f a
abbrev _sn {ι:Type*} {s:Finset ι} {f:ι->G} (h:∀i∈s,0≤f i):=Finset.sum_nonneg h
abbrev _sl {ι:Type*} {s:Finset ι} {f g:ι->G} (h:∀i∈s,f i≤g i):=Finset.sum_le_sum h
lemma _sa {ι:Type*} {s:Finset ι} {f g:ι->G}:∑x∈s,(f x+g x)=(∑x∈s,f x)+∑x∈s,g x:=Finset.sum_add_distrib
lemma _cm {α β:Type*} {s:Finset α} {t:Finset β} {f:α->β->G}:∑x∈s,∑y∈t,f x y=∑y∈t,∑x∈s,f x y:=Finset.sum_comm
lemma _f2 {β:Type*} [AddCommMonoid β] (f:I->β):∑i:I,f i=f 0+f 1:=Fin.sum_univ_two f
lemma _f3 {β:Type*} [AddCommMonoid β] (f:O->β):∑i:O,f i=f 0+f 1+f 2:=Fin.sum_univ_three f
lemma _f4 {β:Type*} [AddCommMonoid β] (f:E->β):∑i:E,f i=f 0+f 1+f 2+f 3:=Fin.sum_univ_four f
abbrev _ab {a:Prop} {b:Sort*} (h1:a) (h2:¬a):b:=absurd h1 h2
abbrev _dn {a b:G} (ha:0≤a) (hb:0≤b):=div_nonneg ha hb
abbrev _mn {a b:G} (ha:0≤a) (hb:0≤b):=mul_nonneg ha hb
abbrev _dp {a b:G} (ha:0<a) (hb:0<b):=div_pos ha hb
abbrev _an {a b:G} (ha:0≤a) (hb:0≤b):=add_nonneg ha hb
abbrev _ll {a b:G} (ha:0<a) (h:a≤b):=Real.log_le_log ha h
abbrev _lp {a:G} (h:1<a):=Real.log_pos h
abbrev _scz {ι:Type*} {s:Finset ι}:∑_∈s,(0:G)=0:=Finset.sum_const_zero
abbrev _lt {α:Type*} [Preorder α] {a b c:α} (h1:a≤b) (h2:b≤c):=le_trans h1 h2
abbrev _lo {α:Type*} [Preorder α] {a b:α} (h:a<b):=le_of_lt h
abbrev _ng {α:Type*} [Preorder α] {a b:α} (h:a<b):=ne_of_gt h
abbrev _la {α:Type*} [PartialOrder α] {a b:α} (h1:a≤b) (h2:b≤a):=le_antisymm h1 h2
abbrev _lln {α:Type*} [PartialOrder α] {a b:α} (h1:a≤b) (h2:a≠b):=lt_of_le_of_ne h1 h2
abbrev _lll {α:Type*} [Preorder α] {a b c:α} (h1:a<b) (h2:b≤c):=lt_of_lt_of_le h1 h2
abbrev _fse {α β M:Type*} [FT α] [FT β] [AddCommMonoid M] (e:α≃β) (f:α->M) (g:β->M) (h:∀x,f x=g (e x)):=Fintype.sum_equiv e f g h
abbrev _epc (α β:Type*):=Equiv.prodComm α β
lemma _ssb {ι:Type*} {s:Finset ι} {f g:ι->G}:∑x∈s,(f x-g x)=(∑x∈s,f x)-∑x∈s,g x:=Finset.sum_sub_distrib f g
lemma _sng {ι:Type*} {s:Finset ι} {f:ι->G}:∑x∈s,-f x=-∑x∈s,f x:=Finset.sum_neg_distrib f
lemma _ld {a b:G} (ha:a≠0) (hb:b≠0):log (a/b)=log a-log b:=Real.log_div ha hb
lemma _lm {a b:G} (ha:a≠0) (hb:b≠0):log (a*b)=log a+log b:=Real.log_mul ha hb
lemma _ds {a:G} (ha:a≠0):a/a=1:=div_self ha
lemma _mo {α:Type*} [MulOneClass α] (a:α):a*1=a:=mul_one a
lemma _om {α:Type*} [MulOneClass α] (a:α):1*a=a:=one_mul a
lemma _az {α:Type*} [AddZeroClass α] (a:α):a+0=a:=add_zero a
abbrev _cf (n:Nat):=Fintype.card_fin n
abbrev _cu {α:Type*} [FT α]:(Finset.univ:Finset α).card=Fintype.card α:=Finset.card_univ
abbrev _sct {ι β:Type*} [AddCommMonoid β] {s:Finset ι} {b:β}:=Finset.sum_const (s:=s) b
section
open scoped Classical
noncomputable def ks {kX kY₁ kY₂:ℕ} (W:Fin kX->Fin kY₁×Fin kY₂ -> G) : Fin (kX*kX)->Fin (kY₁ * kY₁)×Fin (kY₂ * kY₂)->G:= fun x y=>
 let x':=finProdFinEquiv.symm x
 let y1':=finProdFinEquiv.symm y.1
 let y2':=finProdFinEquiv.symm y.2
 W x'.1 (y1'.1,y2'.1)*W x'.2 (y1'.2,y2'.2)
lemma qdb {kX kY₁ kY₂:ℕ} {W:Fin kX->Fin kY₁×Fin kY₂ -> G} (hW:IsBC W) : IsBC (ks W):=by
 constructor
 · intro x y;exact _mn (hW.1 _ _) (hW.1 _ _)
 · intro x;dsimp [ks]
   let e:(Fin (kY₁ * kY₁)×Fin (kY₂ * kY₂)) ≃ ((Fin kY₁×Fin kY₂)×(Fin kY₁×Fin kY₂)):=
    (Equiv.prodCongr finProdFinEquiv.symm finProdFinEquiv.symm).trans (Equiv.prodProdProdComm _ _ _ _)
   have a : (∑ y:Fin (kY₁ * kY₁)×Fin (kY₂ * kY₂),W (finProdFinEquiv.symm x).1 ((finProdFinEquiv.symm y.1).1,(finProdFinEquiv.symm y.2).1) *W (finProdFinEquiv.symm x).2 ((finProdFinEquiv.symm y.1).2,(finProdFinEquiv.symm y.2).2)) = ∑ p:(Fin kY₁×Fin kY₂)×(Fin kY₁×Fin kY₂),W (finProdFinEquiv.symm x).1 p.1*W (finProdFinEquiv.symm x).2 p.2:=by
    refine _fse e _ _ (fun y=>?_)
    rfl
   rw [a,_sp,← Finset.sum_mul_sum,hW.2,hW.2,_mo]
lemma qaf {M₁ M₂ M₁' M₂':ℕ} (h1:0<M₁') (h2:0<M₂') (t:M₁' <= M₁) (v:M₂' <= M₂) (h:Fin M₁ -> Fin M₂ -> G) (ε:G) (g4:((1:G)/((M₁ * M₂:ℕ):G)) * ∑ m₁:Fin M₁,∑ m₂:Fin M₂,h m₁ m₂ <= ε) : ∃ (f₁:Fin M₁' -> Fin M₁) (f₂:Fin M₂' -> Fin M₂), Function.Injective f₁ /\ Function.Injective f₂ /\ ((1:G)/((M₁' * M₂':ℕ):G)) * ∑ m₁:Fin M₁',∑ m₂:Fin M₂',h (f₁ m₁) (f₂ m₂)<=ε:=by
 have h7:0<M₁:=_lll h1 t;have h8:0<M₂:=_lll h2 v
 let shift₁ (s₁:Fin M₁) (j:Fin M₁'):Fin M₁:=
  ⟨(j.1+s₁.1) % M₁,Nat.mod_lt _ h7⟩
 let shift₂ (s₂:Fin M₂) (k:Fin M₂'):Fin M₂:=
  ⟨(k.1+s₂.1) % M₂,Nat.mod_lt _ h8⟩
 have h9:∀ s₁,Function.Injective (shift₁ s₁):=by
  intro s₁ a b hab;have h4:(a.1+s₁.1) % M₁=(b.1+s₁.1) % M₁:=congrArg Fin.val hab;have x:a.1<M₁:=_lll a.2 t;have y:b.1<M₁:=_lll b.2 t;have z:(a.1+s₁.1) ≡ (b.1+s₁.1) [MOD M₁]:=h4;have i:a.1 ≡ b.1 [MOD M₁]:=Nat.ModEq.add_right_cancel' s₁.1 z;rw [Nat.ModEq,Nat.mod_eq_of_lt x,Nat.mod_eq_of_lt y] at i;exact Fin.ext i
 have g0:∀ s₂,Function.Injective (shift₂ s₂):=by
  intro s₂ a b hab;have h4:(a.1+s₂.1) % M₂=(b.1+s₂.1) % M₂:=congrArg Fin.val hab;have x:a.1<M₂:=_lll a.2 v;have y:b.1<M₂:=_lll b.2 v;have z:(a.1+s₂.1) ≡ (b.1+s₂.1) [MOD M₂]:=h4;have i:a.1 ≡ b.1 [MOD M₂]:=Nat.ModEq.add_right_cancel' s₂.1 z;rw [Nat.ModEq,Nat.mod_eq_of_lt x,Nat.mod_eq_of_lt y] at i;exact Fin.ext i
 have q:∀ (j:Fin M₁') (g:Fin M₁ -> G),∑ s₁:Fin M₁,g (shift₁ s₁ j)=∑ m₁:Fin M₁,g m₁:=by
  intro j g
  let e:Fin M₁ ≃ Fin M₁:=
   { toFun:=fun s₁=>shift₁ s₁ j
     invFun:=fun m₁=>⟨(m₁.1+(M₁ - j.1 % M₁)) % M₁,Nat.mod_lt _ h7⟩
     left_inv:=fun s₁=> by
      apply Fin.ext;dsimp [shift₁];have hj:j.1<M₁:=_lll j.2 t;rw [Nat.mod_eq_of_lt hj];have h0:((j.1+s₁.1) % M₁ + (M₁ - j.1)) % M₁=(j.1+s₁.1+(M₁ - j.1)) % M₁:= Nat.mod_add_mod _ _ _;rw [h0];have h3:j.1+s₁.1+(M₁ - j.1)=s₁.1+M₁:=(by omega);rw [h3,Nat.add_mod_right,Nat.mod_eq_of_lt s₁.2]
     right_inv:=fun m₁=> by
      apply Fin.ext;dsimp [shift₁];have hj:j.1<M₁:=_lll j.2 t;rw [Nat.mod_eq_of_lt hj];have h0:(j.1+(m₁.1+(M₁ - j.1)) % M₁) % M₁=(j.1+(m₁.1+(M₁ - j.1))) % M₁:= Nat.add_mod_mod _ _ _;rw [h0];have h3:j.1+(m₁.1+(M₁ - j.1))=m₁.1+M₁:=(by omega);rw [h3,Nat.add_mod_right,Nat.mod_eq_of_lt m₁.2] }
  exact _fse e _ _ (fun _=>rfl)
 have r:∀ (k:Fin M₂') (g:Fin M₂ -> G),∑ s₂:Fin M₂,g (shift₂ s₂ k)=∑ m₂:Fin M₂,g m₂:=by
  intro k g
  let e:Fin M₂ ≃ Fin M₂:=
   { toFun:=fun s₂=>shift₂ s₂ k
     invFun:=fun m₂=>⟨(m₂.1+(M₂ - k.1 % M₂)) % M₂,Nat.mod_lt _ h8⟩
     left_inv:=fun s₂=> by
      apply Fin.ext;dsimp [shift₂];have hk:k.1<M₂:=_lll k.2 v;rw [Nat.mod_eq_of_lt hk];have h0:((k.1+s₂.1) % M₂ + (M₂ - k.1)) % M₂=(k.1+s₂.1+(M₂ - k.1)) % M₂:= Nat.mod_add_mod _ _ _;rw [h0];have h3:k.1+s₂.1+(M₂ - k.1)=s₂.1+M₂:=(by omega);rw [h3,Nat.add_mod_right,Nat.mod_eq_of_lt s₂.2]
     right_inv:=fun m₂=> by
      apply Fin.ext;dsimp [shift₂];have hk:k.1<M₂:=_lll k.2 v;rw [Nat.mod_eq_of_lt hk];have h0:(k.1+(m₂.1+(M₂ - k.1)) % M₂) % M₂=(k.1+(m₂.1+(M₂ - k.1))) % M₂:= Nat.add_mod_mod _ _ _;rw [h0];have h3:k.1+(m₂.1+(M₂ - k.1))=m₂.1+M₂:=(by omega);rw [h3,Nat.add_mod_right,Nat.mod_eq_of_lt m₂.2] }
  exact _fse e _ _ (fun _=>rfl)
 let F:Fin M₁×Fin M₂ -> G:=fun s=>
  ((1:G)/((M₁' * M₂':ℕ):G)) *∑ j:Fin M₁',∑ k:Fin M₂',h (shift₁ s.1 j) (shift₂ s.2 k)
 have g1:∑ s:Fin M₁×Fin M₂,F s = ∑ m₁:Fin M₁,∑ m₂:Fin M₂,h m₁ m₂:=by
  dsimp [F];rw [← _ms,_sp]
  have g2 : (∑ s₁:Fin M₁,∑ s₂:Fin M₂,∑ j:Fin M₁',∑ k:Fin M₂',h (shift₁ s₁ j) (shift₂ s₂ k)) = ∑ j:Fin M₁',∑ k:Fin M₂',∑ s₁:Fin M₁,∑ s₂:Fin M₂,h (shift₁ s₁ j) (shift₂ s₂ k):=by
   calc
     (∑ s₁:Fin M₁,∑ s₂:Fin M₂,∑ j:Fin M₁',∑ k:Fin M₂',h (shift₁ s₁ j) (shift₂ s₂ k)) = ∑ s₁:Fin M₁,∑ j:Fin M₁',∑ s₂:Fin M₂,∑ k:Fin M₂',h (shift₁ s₁ j) (shift₂ s₂ k):=by
       congr 1;ext s₁;exact _cm
     _ = ∑ j:Fin M₁',∑ s₁:Fin M₁,∑ s₂:Fin M₂,∑ k:Fin M₂',h (shift₁ s₁ j) (shift₂ s₂ k):= _cm
     _ = ∑ j:Fin M₁',∑ s₁:Fin M₁,∑ k:Fin M₂',∑ s₂:Fin M₂,h (shift₁ s₁ j) (shift₂ s₂ k):=by
       congr 1;ext j;congr 1;ext s₁;exact _cm
     _ = ∑ j:Fin M₁',∑ k:Fin M₂',∑ s₁:Fin M₁,∑ s₂:Fin M₂,h (shift₁ s₁ j) (shift₂ s₂ k):=by
       congr 1;ext j;exact _cm
  rw [g2]
  have h6:∀ (j:Fin M₁') (k:Fin M₂'),(∑ s₁:Fin M₁,∑ s₂:Fin M₂,h (shift₁ s₁ j) (shift₂ s₂ k)) = ∑ m₁:Fin M₁,∑ m₂:Fin M₂,h m₁ m₂:=by
   intro j k
   calc
     (∑ s₁:Fin M₁,∑ s₂:Fin M₂,h (shift₁ s₁ j) (shift₂ s₂ k)) = ∑ s₁:Fin M₁,∑ m₂:Fin M₂,h (shift₁ s₁ j) m₂:=by
       congr 1;ext s₁;exact r k _
     _ = ∑ m₁:Fin M₁,∑ m₂:Fin M₂,h m₁ m₂:=q j (fun m₁=> ∑ m₂,h m₁ m₂)
  simp_rw [h6];rw [_sct,_cu,_cf,nsmul_eq_mul];rw [_sct,_cu,_cf,nsmul_eq_mul];have g3:((M₁' * M₂':ℕ):G)≠0:=(by positivity);push_cast
  field_simp [g3]
 by_contra hcontra
 push Not at hcontra
 have g5:∑ s:Fin M₁×Fin M₂,ε < ∑ s:Fin M₁×Fin M₂,F s:=by
  refine Finset.sum_lt_sum_of_nonempty ?_ (fun s _=>hcontra (shift₁ s.1) (shift₂ s.2) (h9 s.1) (g0 s.2))
  exact ⟨(⟨0,h7⟩,⟨0,h8⟩),_mu _⟩
 rw [_sct,_cu,Fintype.card_prod,_cf,_cf,nsmul_eq_mul,g1] at g5;have h5:(0:G)<((M₁ * M₂:ℕ):G):=by positivity
 have g6:∑ m₁:Fin M₁,∑ m₂:Fin M₂,h m₁ m₂ <= ((M₁ * M₂:ℕ):G) * ε:=by
  have:=_ml g4 (_lo h5);rw [← mul_assoc,mul_one_div_cancel (_ng h5),_om] at this;exact this
 linarith
lemma vn {kX kY₁ kY₂:ℕ} (e8:0<kX) {W:Fin kX->Fin kY₁×Fin kY₂ -> G} (hW:IsBC W) {R₁ R₂ R₁' R₂':G} (v0:IsBCAchievable (ks W) R₁ R₂) (g2:0<=R₁') (g3:0<=R₂') (h1:R₁'=0\/2*R₁' < R₁) (h2:R₂'=0\/2*R₂' < R₂) : IsBCAchievable W R₁' R₂':=by
 refine ⟨g2,g3,?_⟩
 intro ε hε;obtain ⟨_,_,u8⟩:=v0;obtain ⟨N₀,a1⟩:=u8 ε hε
 have h6:∀ (R R':G),0<=R' -> (R'=0\/2*R' < R)-> ∃ K:ℕ,∀ n ≥ K,Nat.max 1 (Nat.floor ((2:G) ^ ((n:G)*R')))<= Nat.max 1 (Nat.floor ((2:G) ^ (((n/2:ℕ):G)*R))):=by
  intro R R' hR'0 hR';rcases hR' with rfl | e3
  · refine ⟨0,fun n _=>?_⟩
    simp only [mul_zero,Real.rpow_zero,Nat.floor_one,max_self,le_max_iff,le_refl,true_or]
  ·
    have g4:0<R-2*R':=(by linarith);obtain ⟨M,hM⟩:=exists_nat_gt (R' / (R-2*R'))
    refine ⟨2*M,fun n hn=>?_⟩
    have hm:M<=n/2:=(by omega);have e9:(M:G)<=((n/2:ℕ):G):=Nat.cast_le.mpr hm
    have a0:(n:G)<=2*((n/2:ℕ):G)+1:=by
      have:n<=2*(n/2)+1:=(by omega);exact_mod_cast this
    have v1:(n:G)*R' <= ((n/2:ℕ):G)*R:=by
      have v2:R' < (M:G)*(R-2*R'):=(div_lt_iff₀ g4).mp hM;have v3:(M:G)*(R-2*R')<=((n/2:ℕ):G)*(R-2*R'):= _mr e9 (_lo g4);nlinarith
    have u0:(2:G) ^ ((n:G)*R')<=(2:G) ^ (((n/2:ℕ):G)*R):= Real.rpow_le_rpow_of_exponent_le (by norm_num) v1
    exact max_le_max_left 1 (Nat.floor_mono u0)
 obtain ⟨K₁,a2⟩:=h6 R₁ R₁' g2 h1;obtain ⟨K₂,a3⟩:=h6 R₂ R₂' g3 h2
 refine ⟨max (2*N₀) (max K₁ K₂),fun n hn=>?_⟩
 have u1:n/2 ≥ N₀:=by
  have:2*N₀ <= n:=_lt (le_max_left _ _) hn;omega
 have e0:Nat.max 1 (Nat.floor ((2:G) ^ ((n:G)*R₁')))<= Nat.max 1 (Nat.floor ((2:G) ^ (((n/2:ℕ):G)*R₁))):= a2 n (_lt (_lt (le_max_left _ _) (le_max_right _ _)) hn);have e1:Nat.max 1 (Nat.floor ((2:G) ^ ((n:G)*R₂')))<= Nat.max 1 (Nat.floor ((2:G) ^ (((n/2:ℕ):G)*R₂))):= a3 n (_lt (_lt (le_max_right _ _) (le_max_right _ _)) hn);set m:=n/2;set M₁:=Nat.max 1 (Nat.floor ((2:G) ^ ((m:G)*R₁)));set M₂:=Nat.max 1 (Nat.floor ((2:G) ^ ((m:G)*R₂)));set h7:=Nat.max 1 (Nat.floor ((2:G) ^ ((n:G)*R₁')));set h8:=Nat.max 1 (Nat.floor ((2:G) ^ ((n:G)*R₂')));obtain ⟨g1,k,v,e6⟩:=a1 m u1
 let g5:Fin M₁ -> Fin M₂ -> G:=fun m₁ m₂=>
  ∑ y:Fin m->Fin (kY₁ * kY₁)×Fin (kY₂ * kY₂),
    if k (fun i=>(y i).1)≠m₁ \/ v (fun i=>(y i).2)≠m₂
    then ∏ i:Fin m,ks W (g1 m₁ m₂ i) (y i) else 0
 have h4:0<h7:=_lll Nat.zero_lt_one (le_max_left _ _);have h5:0<h8:=_lll Nat.zero_lt_one (le_max_left _ _);obtain ⟨f₁,f₂,a4,a5,e7⟩:= qaf h4 h5 e0 e1 g5 ε e6
 let x₀:Fin kX:=⟨0,e8⟩
 let e:Fin h7->Fin h8->Fin n->Fin kX:=fun a b idx=>
  if h:idx.1<2*m then
    let q:Fin m:=⟨idx.1/2,by omega⟩
    let k3:=finProdFinEquiv.symm (g1 (f₁ a) (f₂ b) q)
    if idx.1 % 2=0 then k3.1 else k3.2
  else x₀
 let g6:Fin M₁ -> Fin h7:=fun c=>
  if h:∃ a:Fin h7,f₁ a=c then Classical.choose h else ⟨0,h4⟩
 let g7:Fin M₂ -> Fin h8:=fun c=>
  if h:∃ b:Fin h8,f₂ b=c then Classical.choose h else ⟨0,h5⟩
 have u2:∀ a,g6 (f₁ a)=a:=fun a=> by
  dsimp [g6];rw [dif_pos ⟨a,rfl⟩];exact a4 (Classical.choose_spec (⟨a,rfl⟩:∃ a',f₁ a'=f₁ a))
 have u3:∀ b,g7 (f₂ b)=b:=fun b=> by
  dsimp [g7];rw [dif_pos ⟨b,rfl⟩];exact a5 (Classical.choose_spec (⟨b,rfl⟩:∃ b',f₂ b'=f₂ b))
 let pack₁ (y₁:Fin n->Fin kY₁):Fin m->Fin (kY₁ * kY₁):=fun q=>
  finProdFinEquiv (y₁ ⟨2*q.1,by omega⟩,y₁ ⟨2*q.1+1,by omega⟩)
 let pack₂ (y₂:Fin n->Fin kY₂):Fin m->Fin (kY₂ * kY₂):=fun q=>
  finProdFinEquiv (y₂ ⟨2*q.1,by omega⟩,y₂ ⟨2*q.1+1,by omega⟩)
 let x:(Fin n->Fin kY₁)->Fin h7:=fun y₁=>g6 (k (pack₁ y₁))
 let h3:(Fin n->Fin kY₂)->Fin h8:=fun y₂=>g7 (v (pack₂ y₂))
 refine ⟨e,x,h3,?_⟩
 have h9:∀ (a:Fin h7) (b:Fin h8),(∑ y:Fin n->Fin kY₁×Fin kY₂,
      if x (fun i=>(y i).1)≠a\/h3 (fun i=>(y i).2)≠b
      then ∏ i:Fin n,W (e a b i) (y i) else 0)<=g5 (f₁ a) (f₂ b):=by
  intro a b
  have e2:∀ y:Fin n->Fin kY₁×Fin kY₂,(if x (fun i=>(y i).1)≠a\/h3 (fun i=>(y i).2)≠b then ∏ i:Fin n,W (e a b i) (y i) else 0)<= (if k (pack₁ (fun i=>(y i).1))≠f₁ a\/v (pack₂ (fun i=>(y i).2))≠f₂ b then ∏ i:Fin n,W (e a b i) (y i) else 0):=by
    intro y;have u9:0<=∏ i:Fin n,W (e a b i) (y i):= Finset.prod_nonneg (fun i _=>hW.1 _ _)
    by_cases hcond:k (pack₁ (fun i=>(y i).1))≠f₁ a\/v (pack₂ (fun i=>(y i).2))≠f₂ b
    · rw [if_pos hcond]
      split_ifs <;> linarith
    · rw [if_neg hcond]
      push Not at hcond
      have v2:x (fun i=>(y i).1)=a:=by
        dsimp [x];rw [hcond.1,u2]
      have v3:h3 (fun i=>(y i).2)=b:=by
        dsimp [h3];rw [hcond.2,u3]
      rw [if_neg (by push Not;exact ⟨v2,v3⟩)]
  refine _lt (_sl (fun y _=>e2 y)) ?_
  let r:=n-2*m
  let g8:Fin n ≃ (Fin m×I) ⊕ Fin r:=
    { toFun:=fun i=>
        if h:i.1<2*m then Sum.inl (⟨i.1/2,by omega⟩,⟨i.1 % 2,Nat.mod_lt _ (by omega)⟩)
        else Sum.inr ⟨i.1-2*m,by omega⟩
      invFun:=fun s=>
        match s with
        | Sum.inl (q,t)=>⟨2*q.1+t.1,by omega⟩
        | Sum.inr j=>⟨2*m+j.1,by omega⟩
      left_inv:=fun i=> by
        apply Fin.ext
        by_cases h:i.1<2*m
        · simp only [dif_pos h];omega
        · simp only [dif_neg h];omega
      right_inv:=fun s=> by
        rcases s with ⟨q,t⟩ | j
        · have e3:2*q.1+t.1<2*m:=(by omega);simp only [dif_pos e3]
          congr 1;apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
        · have g9:¬ (2*m+j.1<2*m):=(by omega);simp only [dif_neg g9]
          congr 1;apply Fin.ext;dsimp;omega }
  let eY:(Fin n->Fin kY₁×Fin kY₂) ≃
      (Fin m->Fin (kY₁ * kY₁)×Fin (kY₂ * kY₂))×(Fin r->Fin kY₁×Fin kY₂):=
    { toFun:=fun y=>
        (fun q=>(finProdFinEquiv ((y ⟨2*q.1,by omega⟩).1,(y ⟨2*q.1+1,by omega⟩).1),finProdFinEquiv ((y ⟨2*q.1,by omega⟩).2,(y ⟨2*q.1+1,by omega⟩).2)),fun j=>y ⟨2*m+j.1,by omega⟩)
      invFun:=fun z i=>
        if h:i.1<2*m then
          let q:Fin m:=⟨i.1/2,by omega⟩
          let p1:=finProdFinEquiv.symm (z.1 q).1
          let p2:=finProdFinEquiv.symm (z.1 q).2
          if i.1 % 2=0 then (p1.1,p2.1) else (p1.2,p2.2)
        else z.2 ⟨i.1-2*m,by omega⟩
      left_inv:=fun y=> by
        funext i
        by_cases h:i.1<2*m
        · simp only [dif_pos h,Equiv.symm_apply_apply]
          by_cases hm:i.1 % 2=0
          · simp only [hm,↓reduceIte];have hi:(⟨2*(i.1/2),by omega⟩:Fin n)=i:=Fin.ext (by dsimp;omega)
            rw [hi]
          · simp only [hm,↓reduceIte];have hi:(⟨2*(i.1/2)+1,by omega⟩:Fin n)=i:=Fin.ext (by dsimp;omega)
            rw [hi]
        · simp only [dif_neg h];have hi:(⟨2*m+(i.1-2*m),by omega⟩:Fin n)=i:=Fin.ext (by dsimp;omega)
          rw [hi]
      right_inv:=fun z=> by
        apply Prod.ext
        · funext q;have h0:2*q.1<2*m:=(by omega);have h1:2*q.1+1<2*m:=(by omega);have u4:(2*q.1) % 2=0:=(by omega);have u5:¬ ((2*q.1+1) % 2=0):=(by omega);have u6:(⟨(2*q.1)/2,by omega⟩:Fin m)=q:=Fin.ext (by dsimp;omega)
          have u7:(⟨(2*q.1+1)/2,by omega⟩:Fin m)=q:=Fin.ext (by dsimp;omega)
          simp only [dif_pos h0,dif_pos h1,u4,u5,↓reduceIte,u6,u7,Prod.mk.eta,Equiv.apply_symm_apply]
        · funext j;have g9:¬ (2*m+j.1<2*m):=(by omega);have hj:(⟨2*m+j.1-2*m,by omega⟩:Fin r)=j:=Fin.ext (by dsimp;omega)
          simp only [dif_neg g9,hj] }
  have k0 : (∑ y:Fin n->Fin kY₁×Fin kY₂,
        if k (pack₁ (fun i=>(y i).1))≠f₁ a\/v (pack₂ (fun i=>(y i).2))≠f₂ b
        then ∏ i:Fin n,W (e a b i) (y i) else 0) =
      ∑ z:(Fin m->Fin (kY₁ * kY₁)×Fin (kY₂ * kY₂))×(Fin r->Fin kY₁×Fin kY₂),(if k (fun q=>(z.1 q).1)≠f₁ a\/v (fun q=>(z.1 q).2)≠f₂ b then ∏ q:Fin m,ks W (g1 (f₁ a) (f₂ b) q) (z.1 q) else 0) *(∏ j:Fin r,W x₀ (z.2 j)):=by
    refine _fse eY _ _ (fun y=>?_)
    have k1:pack₁ (fun i=>(y i).1)=fun q=>((eY y).1 q).1:=rfl;have k2:pack₂ (fun i=>(y i).2)=fun q=>((eY y).1 q).2:=rfl;rw [k1,k2]
    have g0:(∏ i:Fin n,W (e a b i) (y i)) = (∏ q:Fin m,ks W (g1 (f₁ a) (f₂ b) q) ((eY y).1 q)) *(∏ j:Fin r,W x₀ ((eY y).2 j)):=by
      rw [← Fintype.prod_equiv g8.symm _ _ (fun s=>rfl)];rw [Fintype.prod_sum_type,Fintype.prod_prod_type];congr 1
      · refine Finset.prod_congr rfl (fun q _=>?_)
        rw [Fin.prod_univ_two];dsimp [ks,e,g8,eY];have h0:2*q.1<2*m:=(by omega);have h1:2*q.1+1<2*m:=(by omega);have u4:(2*q.1) % 2=0:=(by omega);have u5:¬ ((2*q.1+1) % 2=0):=(by omega);have u6:(⟨(2*q.1)/2,by omega⟩:Fin m)=q:=Fin.ext (by dsimp;omega)
        have u7:(⟨(2*q.1+1)/2,by omega⟩:Fin m)=q:=Fin.ext (by dsimp;omega)
        simp only [dif_pos h0,dif_pos h1,u4,u5,↓reduceIte,Equiv.symm_apply_apply,u6,u7]
      · refine Finset.prod_congr rfl (fun j _=>?_)
        dsimp [e,g8,eY];have g9:¬ (2*m+j.1<2*m):=(by omega);simp only [dif_neg g9]
    split_ifs <;> simp [g0]
  rw [k0,_sp]
  have e4 : (∑ z1:Fin m->Fin (kY₁ * kY₁)×Fin (kY₂ * kY₂),∑ z2:Fin r->Fin kY₁×Fin kY₂,(if k (fun q=>(z1 q).1)≠f₁ a\/v (fun q=>(z1 q).2)≠f₂ b then ∏ q:Fin m,ks W (g1 (f₁ a) (f₂ b) q) (z1 q) else 0) *(∏ j:Fin r,W x₀ (z2 j))) = (∑ z1:Fin m->Fin (kY₁ * kY₁)×Fin (kY₂ * kY₂),
          if k (fun q=>(z1 q).1)≠f₁ a\/v (fun q=>(z1 q).2)≠f₂ b
          then ∏ q:Fin m,ks W (g1 (f₁ a) (f₂ b) q) (z1 q) else 0) *
      (∑ z2:Fin r->Fin kY₁×Fin kY₂,∏ j:Fin r,W x₀ (z2 j)):=by
    rw [← Finset.sum_mul_sum]
  rw [e4]
  have e5:(∑ z2:Fin r->Fin kY₁×Fin kY₂,∏ j:Fin r,W x₀ (z2 j))=1:=by
    rw [← Fintype.prod_sum];simp [hW.2 x₀]
  rw [e5,_mo]
 refine _lt ?_ e7
 refine _ml ?_ (by positivity)
 refine _sl (fun a _=>_sl (fun b _=>h9 a b))
theorem xn {kX kY₁ kY₂:ℕ} (q:0<kX) {W:Fin kX->Fin kY₁×Fin kY₂ -> G} (hW:IsBC W) {R₁ R₂:G} (k:(R₁,R₂) ∈ bcCapacityRegion (ks W)) : (R₁ / 2,R₂ / 2) ∈ bcCapacityRegion W:=by
 rw [bcCapacityRegion,Metric.mem_closure_iff] at k ⊢;intro δ hδ;obtain ⟨⟨r₁,r₂⟩,hach,hdist⟩:=k (δ / 2) (by linarith)
 let b:=max 0 (r₁ / 2 - δ / 4)
 let e:=max 0 (r₂ / 2 - δ / 4)
 have t:b=0\/2*b<r₁:=by
  by_cases h:r₁ / 2 - δ / 4<=0
  · left;exact max_eq_left h
  · right;push Not at h;dsimp [b];rw [max_eq_right (_lo h)];linarith
 have v:e=0\/2*e<r₂:=by
  by_cases h:r₂ / 2 - δ / 4<=0
  · left;exact max_eq_left h
  · right;push Not at h;dsimp [e];rw [max_eq_right (_lo h)];linarith
 refine ⟨(b,e),vn q hW hach (le_max_left _ _) (le_max_left _ _) t v,?_⟩
 rw [Prod.dist_eq] at hdist ⊢;rw [max_lt_iff] at hdist ⊢;rw [Real.dist_eq] at hdist ⊢;have i:0<=r₁:=hach.1;have j:0<=r₂:=hach.2.1
 have a:∀ (R r:G),0<=r->|R-r| < δ / 2->|R/2-max 0 (r/2 - δ / 4)| < δ:=by
  intro R r hr hRr;rw [abs_lt] at hRr ⊢
  by_cases h:r/2 - δ / 4<=0
  · rw [max_eq_left h];constructor <;> linarith
  · push Not at h;rw [max_eq_right (_lo h)];constructor <;> linarith
 exact ⟨a R₁ r₁ i hdist.1,a R₂ r₂ j hdist.2⟩
lemma k6 {X Y₁ Y₂:Type*} [FT X] [FT Y₁] [FT Y₂] {W:X->Y₁×Y₂ -> G} {C:G} (hC:∀ (kQ kU kV:ℕ) (P:Fin kQ×Fin kU×Fin kV×X->G), (∀ t,0<=P t)->(∑ t,P t=1)->
   let joint:(Fin kQ×Fin kU×Fin kV×X)×(Y₁×Y₂)->G:=
    fun z=>P z.1*W z.1.2.2.2 z.2
   let IQU_Y1:=mi (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) joint)
   let IQV_Y2:=mi (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) joint)
   let IU_Y1_Q:=cmi (push (fun z=>(z.1.2.1,z.2.1,z.1.1)) joint)
   let IV_Y2_Q:=cmi (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) joint)
   let IUV_Q:=cmi (push (fun t=>(t.2.1,t.2.2.1,t.1)) P)
   min (IQU_Y1+IV_Y2_Q-IUV_Q) (IU_Y1_Q+IQV_Y2-IUV_Q)<=C) :
  ∀ p ∈ martonInnerBound W,p.1+p.2<=C:=by
 have a:IsClosed {p:G×G | p.1+p.2<=C}:= isClosed_le (continuous_fst.add continuous_snd) continuous_const
 have b:martonInnerBound W ⊆ {p:G×G | p.1+p.2<=C}:=by
  refine closure_minimal ?_ a
  rintro p ⟨_,_,kQ,kU,kV,P,hPnn,hPsum,_,_,hsum1,hsum2⟩
  exact _lt (le_min hsum1 hsum2) (hC kQ kU kV P hPnn hPsum)
 exact fun p hp=>b hp
theorem jd {kX kY₁ kY₂:ℕ} (j:0<kX) (W:Fin kX->Fin kY₁×Fin kY₂ -> G) (hW:IsBC W) (C:G) (a:∀ (kQ kU kV:ℕ) (P:Fin kQ×Fin kU×Fin kV×Fin kX->G), (∀ t,0<=P t)->(∑ t,P t=1)->
   let joint:(Fin kQ×Fin kU×Fin kV×Fin kX)×(Fin kY₁×Fin kY₂)->G:=
    fun z=>P z.1*W z.1.2.2.2 z.2
   let IQU_Y1:=mi (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) joint)
   let IQV_Y2:=mi (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) joint)
   let IU_Y1_Q:=cmi (push (fun z=>(z.1.2.1,z.2.1,z.1.1)) joint)
   let IV_Y2_Q:=cmi (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) joint)
   let IUV_Q:=cmi (push (fun t=>(t.2.1,t.2.2.1,t.1)) P)
   min (IQU_Y1+IV_Y2_Q-IUV_Q) (IU_Y1_Q+IQV_Y2-IUV_Q)<=C)
  (R₁ R₂:G)
  (b:(R₁,R₂) ∈ martonInnerBound (ks W))
  (k:2*C<R₁ + R₂) :
  ¬ (type_of% @OMA.S_itp_broadcast_channel.main):=by
 intro hmain
 have e:(R₁,R₂) ∈ bcCapacityRegion (ks W):=by
  rw [hmain (kX*kX) (kY₁ * kY₁) (kY₂ * kY₂) (ks W) (qdb hW)]
  exact b
 have h:(R₁ / 2,R₂ / 2) ∈ bcCapacityRegion W:= xn j hW e
 have i:(R₁ / 2,R₂ / 2) ∈ martonInnerBound W:=by
  rw [← hmain kX kY₁ kY₂ W hW]
  exact h
 have q:R₁ / 2+R₂ / 2<=C:=k6 a _ i
 linarith
end
section
open scoped Classical
def qf {α:Type*} [FT α] (p:α -> G):Prop:= (∀ a,0<=p a)/\ ∑ a,p a=1
noncomputable def o {α:Type*} [FT α] (p:α -> G):G:= ∑ a,negMulLog (p a)
noncomputable def z9 {α β:Type*} [FT α] [FT β] (p:α×β -> G):G:= o (push Prod.fst p)+o (push Prod.snd p)-o p
noncomputable def zl {α β γ:Type*} [FT α] [FT β] [FT γ] (p:α×β×γ -> G):G:= o (push (fun t=>(t.1,t.2.2)) p)+o (push (fun t=>(t.2.1,t.2.2)) p) - o p-o (push (fun t=>t.2.2) p)
noncomputable def klN {α:Type*} [FT α] (p q:α -> G):G:= ∑ a,if p a=0 then 0 else p a*log (p a/q a)
lemma w5 {α:Type*} [FT α] (p:α -> G) : ent p=o p/log 2:=by
 simp [ent,o,_sd]
lemma z7 {α β:Type*} [FT α] [FT β] (p:α×β -> G) : mi p=z9 p/log 2:=by
 simp [mi,z9,w5];ring
lemma zp {α β γ:Type*} [FT α] [FT β] [FT γ] (p:α×β×γ -> G) : cmi p=zl p/log 2:=by
 simp [cmi,zl,w5];ring
lemma qe {α β:Type*} [FT α] {f:α -> β} {p:α -> G} (hp:∀ a,0<=p a) (b:β):0<=push f p b:= _sn (fun a _=> by split_ifs <;> [exact hp a;exact le_rfl])
lemma wd {α β:Type*} [FT α] [FT β] (f:α -> β) (p:α -> G) : ∑ b:β,push f p b=∑ a:α,p a:=by
 simp only [push];rw [_cm]
 refine _sr (fun a _=>?_)
 simp
lemma qk {α β:Type*} [FT α] [FT β] {f:α -> β} {p:α -> G} (hp:qf p):qf (push f p):= ⟨qe hp.1,by rw [wd,hp.2]⟩
lemma T {α β γ:Type*} [FT α] [FT β] (g:β -> γ) (f:α -> β) (p:α -> G) : push g (push f p)=push (g ∘ f) p:=by
 funext c;simp only [push,Function.comp_apply]
 trans ∑ b:β,∑ a:α,if g b=c then (if f a=b then p a else 0) else 0
 · refine _sr (fun b _=>?_)
   split_ifs <;> simp
 · rw [_cm]
   refine _sr (fun a _=>?_)
   have:(∑ b:β,if g b=c then if f a=b then p a else 0 else 0) = ∑ b:β,if b=f a then (if g (f a)=c then p a else 0) else 0:=by
    refine _sr (fun b _=>?_)
    by_cases h1:f a=b
    · subst h1;simp
    · have e:b≠f a:=Ne.symm h1;simp [h1,e]
   rw [this];simp
lemma zb {α β:Type*} [FT α] (e:α ≃ β) (p:α -> G) (b:β) : push e p b=p (e.symm b):=by
 simp only [push];have:∀ a:α,(e a=b)↔(a=e.symm b):=fun a=>(Equiv.eq_symm_apply e).symm;simp_rw [this];simp
lemma qaq {α β:Type*} [FT α] {f:α -> β} {p:α -> G} (hp:∀ a,0<=p a) (a:α):p a<=push f p (f a):=by
 simp only [push]
 calc p a=(if f a=f a then p a else 0):=by simp
 _<= ∑ y:α,if f y=f a then p y else 0:= Finset.single_le_sum (f:=fun y=> if f y=f a then p y else 0) (fun y _=> by split_ifs <;> [exact hp y;exact le_rfl]) (_mu a)
lemma qa {α β:Type*} [FT α] [FT β] (e:α ≃ β) (p:α -> G) : o (push e p)=o p:=by
 simp only [o]
 refine _fse e.symm _ _ (fun b=>?_)
 rw [zb]
lemma qbv {α:Type*} [FT α] {p:α -> G} (hp:qf p):0<=o p:=by
 refine _sn (fun a _=>?_)
 have e:p a<=1:=by
  calc p a<= ∑ b,p b:=Finset.single_le_sum (fun b _=>hp.1 b) (_mu a)
  _ = 1:=hp.2
 exact Real.negMulLog_nonneg (hp.1 a) e
lemma wl {a b:G} (ha:0<=a) (hb:0<b) : a-b<= if a=0 then 0 else a*log (a/b):=by
 by_cases ha0:a=0
 · rw [if_pos ha0];linarith
 · rw [if_neg ha0];have e:0<a:=_lln ha (Ne.symm ha0);have i:log (b/a)<=b/a-1:=Real.log_le_sub_one_of_pos (_dp hb e)
   have j:-log (a/b)=log (b/a):=by
    rw [← Real.log_inv,inv_div]
   have h:1-b/a<=log (a/b):=(by linarith);have k:=_ml h ha
   have q:a*(1-b/a)=a-b:=(by field_simp [ha0]);linarith
lemma xo {α:Type*} [FT α] {p q:α -> G} (hp:∀ a,0<=p a) (hq:∀ a,0<=q a) (e:∀ a,q a=0->p a=0) (i:∑ a,p a=∑ a,q a) : 0<=klN p q:=by
 have b:∀ a,p a-q a<= if p a=0 then 0 else p a*log (p a/q a):=by
  intro a
  by_cases hpa:p a=0
  · rw [if_pos hpa];linarith [hq a]
  · have j:0<q a:=_lln (hq a) (fun h=>hpa (e a h.symm));exact wl (hp a) j
 have:=_sl (fun a (_:a ∈ Finset.univ)=>b a);rw [_ssb,i,sub_self] at this;exact this
lemma qdc {a₁ a₂ b₁ b₂:G} (y:0<=a₁) (z:0<=a₂) (h5:0<=b₁) (h6:0<=b₂) (h1:b₁=0->a₁=0) (h2:b₂=0->a₂=0) : (if a₁ + a₂=0 then 0 else (a₁ + a₂)*log ((a₁ + a₂)/(b₁ + b₂)))<= (if a₁=0 then 0 else a₁ * log (a₁ / b₁)) + (if a₂=0 then 0 else a₂ * log (a₂ / b₂)):=by
 by_cases ha12:a₁ + a₂=0
 · have h7:a₁=0:=(by linarith);have h8:a₂=0:=(by linarith);simp [h7,h8]
 · rw [if_neg ha12];have i:0<a₁ + a₂:=_lln (_an y z) (Ne.symm ha12)
   have e:0<b₁ + b₂:=by
    by_contra hle;push Not at hle
    have h0:b₁=0:=(by linarith);have h3:b₂=0:=(by linarith);exact ha12 (by rw [h1 h0,h2 h3,_az])
   have q:∀ {a b:G},0<=a->0<=b->(b=0->a=0)-> a-b*((a₁ + a₂)/(b₁ + b₂))<= (if a=0 then 0 else a*log (a/b)) -a*log ((a₁ + a₂)/(b₁ + b₂)):=by
    intro a b ha hb hab
    by_cases ha0:a=0
    · subst ha0;simp only [↓reduceIte,zero_mul,sub_zero,zero_sub];have:0<=b*((a₁ + a₂)/(b₁ + b₂)):=_mn hb (_dn (_lo i) (_lo e));linarith
    · rw [if_neg ha0];have t:0<a:=_lln ha (Ne.symm ha0);have k:0<b:=_lln hb (fun h=>ha0 (hab h.symm));have v:0<b*((a₁ + a₂)/(b₁ + b₂)):= mul_pos k (_dp i e);have j:=wl ha v;rw [if_neg ha0] at j
      have h4:log (a/(b*((a₁ + a₂)/(b₁ + b₂)))) = log (a/b)-log ((a₁ + a₂)/(b₁ + b₂)):=by
       rw [div_mul_eq_div_div,_ld (_ng (_dp t k)) (_ng (_dp i e))]
      rw [h4,mul_sub] at j;exact j
   have p1:=q y h5 h1;have p2:=q z h6 h2
   have x:(a₁ - b₁ * ((a₁ + a₂)/(b₁ + b₂)))+(a₂ - b₂ * ((a₁ + a₂)/(b₁ + b₂)))=0:=by
    have r:b₁ + b₂ ≠ 0:=_ng e;field_simp [r];ring
   linarith
lemma wp {α β:Type*} [FT α] [FT β] {p:α×β -> G} (hp:∀ x,0<=p x) : o (push Prod.snd p)-o p = ∑ x:α×β,if p x=0 then 0 else p x*log (p x/push Prod.snd p x.2):=by
 have q:o (push Prod.snd p) = ∑ x:α×β,if p x=0 then 0 else -(p x*log (push Prod.snd p x.2)):=by
   simp only [o,negMulLog];rw [Fintype.sum_prod_type_right]
   refine _sr (fun b _=>?_)
   have k:push Prod.snd p b=∑ a:α,p (a,b):=by
    simp only [push,Fintype.sum_prod_type_right]
    trans ∑ b':β,if b'=b then ∑ a:α,p (a,b') else 0
    · refine _sr (fun b' _=>?_)
      split_ifs <;> simp
    · simp
   simp_rw [k]
   have j:∀ a:α,(if p (a,b)=0 then (0:G) else -(p (a,b)*log (∑ a',p (a',b)))) = -(p (a,b)*log (∑ a',p (a',b))):=by
    intro a;split_ifs with h <;> [simp [h];rfl]
   simp_rw [j];rw [_sng,← _sm,neg_mul]
 have r:o p=∑ x:α×β,if p x=0 then 0 else -(p x*log (p x)):=by
   simp only [o,negMulLog]
   refine _sr (fun x _=>?_)
   split_ifs with h <;> [simp [h];ring]
 rw [q,r,← _ssb]
 refine _sr (fun x _=>?_)
 by_cases hpx:p x=0
 · simp [hpx]
 · rw [if_neg hpx,if_neg hpx,if_neg hpx];have e:0<p x:=_lln (hp x) (Ne.symm hpx);have i:0<push Prod.snd p x.2:=_lll e (qaq hp x);rw [_ld (_ng e) (_ng i)];ring
lemma we {α β:Type*} [FT α] [FT β] {p₁ p₂:α×β -> G} (i:∀ x,0<=p₁ x) (j:∀ x,0<=p₂ x) {t:G} (q:0<=t) (h1:t<=1) :
  let p:=fun x=>(1-t)*p₁ x+t*p₂ x
  o (push Prod.snd p)-o p<=
  (1-t)*(o (push Prod.snd p₁)-o p₁) +
  t*(o (push Prod.snd p₂)-o p₂):=by
 intro p
 have k:∀ x,0<=p x:=fun x=>_an (_mn (by linarith) (i x)) (_mn q (j x))
 rw [wp k,wp i,wp j]
 rw [_ms,_ms,← _sa]
 refine _sl (fun x _=>?_)
 have e:push Prod.snd p x.2 = (1-t)*push Prod.snd p₁ x.2+t*push Prod.snd p₂ x.2:=by
  simp only [push,p,_ms,← _sa]
  refine _sr (fun y _=>?_)
  split_ifs <;> ring
 rw [e]
 have r:(1-t)*push Prod.snd p₁ x.2=0->(1-t)*p₁ x=0:=by
  intro h0
  rcases mul_eq_zero.mp h0 with h1t | hpb
  · simp [h1t]
  · have:p₁ x=0:=_la (hpb ▸ qaq i x) (i x);simp [this]
 have v:t*push Prod.snd p₂ x.2=0->t*p₂ x=0:=by
  intro h0
  rcases mul_eq_zero.mp h0 with ht | hpb
  · simp [ht]
  · have:p₂ x=0:=_la (hpb ▸ qaq j x) (j x);simp [this]
 have z:=qdc (_mn (by linarith) (i x)) (_mn q (j x)) (_mn (by linarith) (qe i x.2)) (_mn q (qe j x.2)) r v
 refine _lt z ?_
 have h:∀ {c a b:G},0<=c-> (if c*a=0 then 0 else c*a*log (c*a/(c*b))) = c*(if a=0 then 0 else a*log (a/b)):=by
  intro c a b hc
  by_cases hc0:c=0
  · simp [hc0]
  · by_cases ha0:a=0
    · simp [ha0]
    · rw [if_neg (mul_ne_zero hc0 ha0),if_neg ha0,mul_div_mul_left _ _ hc0];ring
 rw [h (by linarith),h q]
lemma kh {α β:Type*} [FT α] [FT β] {p:α×β -> G} (hp:qf p) : 0<=z9 p:=by
 let q:α×β -> G:=fun x=>push Prod.fst p x.1*push Prod.snd p x.2
 have r:∀ x,0<=q x:=fun x=>_mn (qe hp.1 x.1) (qe hp.1 x.2)
 have t:∑ x:α×β,q x=1:=by
  dsimp [q];rw [_sp,← Finset.sum_mul_sum,wd,wd,hp.2,_mo]
 have v:∀ x,q x=0->p x=0:=by
  intro x hx;rcases mul_eq_zero.mp hx with h1 | h2
  · exact _la (h1 ▸ qaq hp.1 x) (hp.1 x)
  · exact _la (h2 ▸ qaq hp.1 x) (hp.1 x)
 have y:z9 p=klN p q:=by
  have hf:o (push Prod.fst p) = ∑ x:α×β,if p x=0 then 0 else -(p x*log (push Prod.fst p x.1)):=by
    simp only [o,negMulLog];rw [_sp]
    refine _sr (fun a _=>?_)
    have z:push Prod.fst p a=∑ b:β,p (a,b):=by
     simp only [push,_sp]
     trans ∑ a':α,if a'=a then ∑ b:β,p (a',b) else 0
     · refine _sr (fun a' _=>?_);split_ifs <;> simp
     · simp
    simp_rw [z];have hz:∀ b:β,(if p (a,b)=0 then (0:G) else -(p (a,b)*log (∑ b',p (a,b')))) = -(p (a,b)*log (∑ b',p (a,b'))):=fun b=> by split_ifs with h <;> [simp [h];rfl]
    simp_rw [hz];rw [_sng,← _sm,neg_mul]
  have hs:o (push Prod.snd p)-o p = ∑ x:α×β,if p x=0 then 0 else p x*log (p x/push Prod.snd p x.2):= wp hp.1;dsimp [z9,klN];rw [add_sub_assoc,hf,hs,← _sa]
  refine _sr (fun x _=>?_)
  by_cases hpx:p x=0
  · simp [hpx]
  · rw [if_neg hpx,if_neg hpx,if_neg hpx];have i:0<p x:=_lln (hp.1 x) (Ne.symm hpx);have k:0<q x:=_lln (r x) (fun h=>hpx (v x h.symm))
    have j:0<push Prod.fst p x.1:=by
     by_contra hle;push Not at hle
     have:push Prod.fst p x.1=0:=_la hle (qe hp.1 x.1);exact _ng k (by simp [q,this])
    have e:0<push Prod.snd p x.2:=by
     by_contra hle;push Not at hle
     have:push Prod.snd p x.2=0:=_la hle (qe hp.1 x.2);exact _ng k (by simp [q,this])
    dsimp [q];rw [_ld (_ng i) (_ng e),_ld (_ng i) (_ng (mul_pos j e)),_lm (_ng j) (_ng e)];ring
 rw [y];exact xo hp.1 r v (by rw [hp.2,t])
lemma w9 {α γ:Type*} [FT α] [FT γ] {p:α×γ -> G} (hp:∀ x,0<=p x) :
   let pC:=push Prod.snd p
   o p=o pC + ∑ c:γ,if pC c=0 then 0 else pC c*o (fun a=>p (a,c)/pC c):=by
 intro pC
 have b:∀ c,pC c=∑ a:α,p (a,c):=by
   intro c;simp only [pC,push,Fintype.sum_prod_type_right]
   trans ∑ c':γ,if c'=c then ∑ a:α,p (a,c') else 0
   · refine _sr (fun c' _=>?_);split_ifs <;> simp
   · simp
 simp only [o,negMulLog]
 rw [Fintype.sum_prod_type_right,← _sa]
 refine _sr (fun c _=>?_)
 by_cases hc:pC c=0
 · rw [if_pos hc,hc];simp only [neg_zero,zero_mul,_az]
   refine _sz (fun a _=>?_)
   have j:p (a,c)<= ∑ a':α,p (a',c):= Finset.single_le_sum (fun a' _=>hp (a',c)) (_mu a)
   have k:p (a,c)=0:=_la (by linarith [b c]) (hp (a,c))
   simp [k]
 · rw [if_neg hc];have e:0<pC c:=_lln (qe hp c) (Ne.symm hc);rw [_ms]
   have i:-pC c*log (pC c)=∑ a:α,-(p (a,c)*log (pC c)):=by
     rw [_sng,← _sm,← b c,neg_mul]
   rw [i,← _sa]
   refine _sr (fun a _=>?_)
   by_cases ha:p (a,c)=0
   · simp [ha]
   · have h:0<p (a,c):=_lln (hp (a,c)) (Ne.symm ha);rw [_ld (_ng h) (_ng e)];field_simp [hc];ring
lemma qby {α β γ:Type*} [FT α] [FT β] [FT γ] {p:α×β×γ -> G} (hp:∀ x,0<=p x) :
   let pC:=push (fun t:α×β×γ=>t.2.2) p
   zl p=∑ c:γ,if pC c=0 then 0 else pC c*z9 (fun ab:α×β=>p (ab.1,ab.2,c)/pC c):=by
 intro pC
 let j:α×γ -> G:=push (fun t=>(t.1,t.2.2)) p
 let k:β×γ -> G:=push (fun t=>(t.2.1,t.2.2)) p
 let i:(α×β)×γ -> G:=push (fun t=>((t.1,t.2.1),t.2.2)) p
 have h1:=w9 (p:=j) (qe hp)
 have h2:=w9 (p:=k) (qe hp)
 have h3:=w9 (p:=i) (qe hp)
 have v:push Prod.snd j=pC:=by dsimp [j,pC];rw [T];rfl
 have y:push Prod.snd k=pC:=by dsimp [k,pC];rw [T];rfl
 have z:push Prod.snd i=pC:=by dsimp [i,pC];rw [T];rfl
 have h0:o i=o p:=by
   let e:(α×β×γ) ≃ ((α×β)×γ):=(Equiv.prodAssoc α β γ).symm
   exact qa e p
 rw [v] at h1;rw [y] at h2;rw [z,h0] at h3
 have h4:zl p=o j+o k-o p-o pC:=rfl
 rw [h4,h1,h2,h3]
 have q : (o pC + ∑ c:γ,if pC c=0 then 0 else pC c*o (fun a=>j (a,c)/pC c)) +(o pC + ∑ c:γ,if pC c=0 then 0 else pC c*o (fun b=>k (b,c)/pC c)) -(o pC + ∑ c:γ,if pC c=0 then 0 else pC c*o (fun ab=>i (ab,c)/pC c)) -o pC = ∑ c:γ,if pC c=0 then 0 else pC c*(o (fun a=>j (a,c)/pC c)+o (fun b=>k (b,c)/pC c) -o (fun ab=>i (ab,c)/pC c)):=by
   have r:∀ (f g h:γ -> G),(o pC + ∑ c,f c)+(o pC + ∑ c,g c)-(o pC + ∑ c,h c)-o pC = ∑ c,(f c+g c-h c):=by
    intro f g h;rw [_ssb,_sa];ring
   rw [r]
   refine _sr (fun c _=>?_)
   split_ifs <;> ring
 rw [q]
 refine _sr (fun c _=>?_)
 by_cases hc:pC c=0
 · simp [hc]
 · rw [if_neg hc,if_neg hc];congr 1;dsimp [z9]
   have h5:(fun ab:α×β=>i (ab,c)/pC c)=(fun ab=>p (ab.1,ab.2,c)/pC c):=by
    funext ab;congr 1
    let e:(α×β×γ) ≃ ((α×β)×γ):=(Equiv.prodAssoc α β γ).symm
    exact zb e p (ab,c)
   have hA:push Prod.fst (fun ab:α×β=>p (ab.1,ab.2,c)/pC c) = fun a=>j (a,c)/pC c:=by
    funext a;simp only [push,j,_sp];rw [_sd]
    trans ∑ a':α,∑ b:β,if a'=a then p (a',b,c)/pC c else 0
    · refine _sr (fun a' _=>_sr (fun b _=>?_))
      split_ifs <;> simp
    · trans ∑ a':α,∑ b:β,∑ c':γ,if (a',c')=(a,c) then p (a',b,c')/pC c else 0
      · refine _sr (fun a' _=>_sr (fun b _=>?_))
        have:(∑ c':γ,if (a',c')=(a,c) then p (a',b,c')/pC c else 0) = ∑ c':γ,if c'=c then (if a'=a then p (a',b,c')/pC c else 0) else 0:=by
         refine _sr (fun c' _=>?_)
         by_cases h1':c'=c <;> by_cases h2':a'=a <;> simp [h1',h2']
        rw [this];simp
      · refine _sr (fun a' _=>?_)
        rw [_sd]
        refine _sr (fun b _=>?_)
        rw [_sd]
        refine _sr (fun c' _=>?_)
        split_ifs <;> simp
   have hB:push Prod.snd (fun ab:α×β=>p (ab.1,ab.2,c)/pC c) = fun b=>k (b,c)/pC c:=by
    funext b;simp only [push,k,_sp];rw [_sd]
    trans ∑ a:α,∑ b':β,∑ c':γ,if (b',c')=(b,c) then p (a,b',c')/pC c else 0
    · refine _sr (fun a _=>_sr (fun b' _=>?_))
      have:(∑ c':γ,if (b',c')=(b,c) then p (a,b',c')/pC c else 0) = ∑ c':γ,if c'=c then (if b'=b then p (a,b',c')/pC c else 0) else 0:=by
        refine _sr (fun c' _=>?_)
        by_cases h1':c'=c <;> by_cases h2':b'=b <;> simp [h1',h2']
      rw [this];simp
    · refine _sr (fun a _=>?_)
      rw [_sd]
      refine _sr (fun b' _=>?_)
      rw [_sd]
      refine _sr (fun c' _=>?_)
      split_ifs <;> simp
   rw [h5,hA,hB]
lemma ww {α β γ:Type*} [FT α] [FT β] [FT γ] {p:α×β×γ -> G} (hp:∀ x,0<=p x):0<=zl p:=by
 rw [qby hp]
 refine _sn (fun c _=>?_)
 by_cases hc:push (fun t:α×β×γ=>t.2.2) p c=0
 · rw [if_pos hc]
 · rw [if_neg hc];have e:0<push (fun t:α×β×γ=>t.2.2) p c:= _lln (qe hp c) (Ne.symm hc)
   refine _mn (_lo e) (kh ?_)
   refine ⟨fun ab=>_dn (hp (ab.1,ab.2,c)) (_lo e),?_⟩
   rw [← _sd,div_eq_one_iff_eq (_ng e)];simp only [push,_sp]
   refine _sr (fun a _=>_sr (fun b _=>?_))
   simp
lemma xp {X Y₁ Y₂:Type*} [FT X] [FT Y₁] [FT Y₂] {W:X->Y₁×Y₂ -> G} (hW:IsBC W) {kQ kU kV:ℕ} {P:Fin kQ×Fin kU×Fin kV×X->G} (hP:qf P) {S:G} (g0:0<=S) (g1:S<=mi (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y₁×Y₂)=> ((z.1.1,z.1.2.1),z.2.1)) (fun z=>P z.1*W z.1.2.2.2 z.2)) + cmi (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y₁×Y₂)=> (z.1.2.2.1,z.2.2,z.1.1)) (fun z=>P z.1*W z.1.2.2.2 z.2)) - cmi (push (fun t:Fin kQ×Fin kU×Fin kV×X=>(t.2.1,t.2.2.1,t.1)) P)) (g2:S<=cmi (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y₁×Y₂)=> (z.1.2.1,z.2.1,z.1.1)) (fun z=>P z.1*W z.1.2.2.2 z.2)) + mi (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y₁×Y₂)=> ((z.1.1,z.1.2.2.1),z.2.2)) (fun z=>P z.1*W z.1.2.2.2 z.2)) - cmi (push (fun t:Fin kQ×Fin kU×Fin kV×X=>(t.2.1,t.2.2.1,t.1)) P)) : ∃ R₁ R₂:G,R₁ + R₂=S/\(R₁,R₂) ∈ martonInnerBound W:=by
 let a:(Fin kQ×Fin kU×Fin kV×X)×(Y₁×Y₂)->G:=
   fun z=>P z.1*W z.1.2.2.2 z.2
 have k:qf a:=by
   refine ⟨fun z=>_mn (hP.1 z.1) (hW.1 _ _),?_⟩
   rw [_sp];simp_rw [a,← _ms,hW.2,_mo];exact hP.2
 set b:=mi (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) a);set i:=mi (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) a);set v:=cmi (push (fun z=>(z.1.2.1,z.2.1,z.1.1)) a);set j:=cmi (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) a);set q:=cmi (push (fun t=>(t.2.1,t.2.2.1,t.1)) P);have r:0<log 2:=_lp (by norm_num)
 have x:0<=b:=by
   dsimp [b];rw [z7];exact _dn (kh (qk k)) (_lo r)
 have h0:0<=i:=by
   dsimp [i];rw [z7];exact _dn (kh (qk k)) (_lo r)
 have h8:0<=q:=by
   dsimp [q];rw [zp];exact _dn (ww (qe hP.1)) (_lo r)
 have y:j<=i:=by
   have g3:i-j=mi (push (fun z=>(z.1.1,z.2.2)) a):=by
     simp only [i,j,mi,cmi]
     have h1:push Prod.fst (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y₁×Y₂)=>
         ((z.1.1,z.1.2.2.1),z.2.2)) a) =
       push (fun z=>(z.1.1,z.1.2.2.1)) a:=by rw [T];rfl
     have h2:push Prod.snd (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y₁×Y₂)=>
         ((z.1.1,z.1.2.2.1),z.2.2)) a) =
       push (fun z=>z.2.2) a:=by rw [T];rfl
     have h3:push (fun t:Fin kV×Y₂×Fin kQ=>(t.1,t.2.2)) (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y₁×Y₂)=>
          (z.1.2.2.1,z.2.2,z.1.1)) a) =
       push (fun z=>(z.1.2.2.1,z.1.1)) a:=by rw [T];rfl
     have h4:push (fun t:Fin kV×Y₂×Fin kQ=>(t.2.1,t.2.2)) (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y₁×Y₂)=>
          (z.1.2.2.1,z.2.2,z.1.1)) a) =
       push (fun z=>(z.2.2,z.1.1)) a:=by rw [T];rfl
     have h5:push (fun t:Fin kV×Y₂×Fin kQ=>t.2.2) (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y₁×Y₂)=>
          (z.1.2.2.1,z.2.2,z.1.1)) a) =
       push (fun z=>z.1.1) a:=by rw [T];rfl
     have h6:push Prod.fst (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y₁×Y₂)=>
         (z.1.1,z.2.2)) a)=push (fun z=>z.1.1) a:=by rw [T];rfl
     have h7:push Prod.snd (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y₁×Y₂)=>
         (z.1.1,z.2.2)) a)=push (fun z=>z.2.2) a:=by rw [T];rfl
     rw [h1,h2,h3,h4,h5,h6,h7]
     have g4:ent (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y₁×Y₂)=>
         (z.1.1,z.1.2.2.1)) a) =
       ent (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y₁×Y₂)=>
         (z.1.2.2.1,z.1.1)) a):=by
      simp only [w5];congr 1;have:push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y₁×Y₂)=>(z.1.2.2.1,z.1.1)) a = push (_epc (Fin kQ) (Fin kV)) (push (fun z=>(z.1.1,z.1.2.2.1)) a):=(by rw [T];rfl);rw [this,qa]
     have g5:ent (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y₁×Y₂)=>
         (z.2.2,z.1.1)) a) =
       ent (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y₁×Y₂)=>
         (z.1.1,z.2.2)) a):=by
      simp only [w5];congr 1;have:push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y₁×Y₂)=>(z.1.1,z.2.2)) a = push (_epc Y₂ (Fin kQ)) (push (fun z=>(z.2.2,z.1.1)) a):=(by rw [T];rfl);rw [this,qa]
     have g6:ent (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y₁×Y₂)=>
         ((z.1.1,z.1.2.2.1),z.2.2)) a) =
       ent (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y₁×Y₂)=>
         (z.1.2.2.1,z.2.2,z.1.1)) a):=by
      simp only [w5];congr 1
      let e:((Fin kQ×Fin kV)×Y₂) ≃ (Fin kV×Y₂×Fin kQ):=
       { toFun:=fun t=>(t.1.2,t.2,t.1.1)
         invFun:=fun t=>((t.2.2,t.1),t.2.1)
         left_inv:=fun _=>rfl
         right_inv:=fun _=>rfl }
      have:push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y₁×Y₂)=>
          (z.1.2.2.1,z.2.2,z.1.1)) a =
         push e (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) a):=by rw [T];rfl
      rw [this,qa]
     rw [g4,g5,g6];ring
   have h9:0<=mi (push (fun z=>(z.1.1,z.2.2)) a):=by
     rw [z7];exact _dn (kh (qk k)) (_lo r)
   linarith
 let R₁:=min b S
 let R₂:=S-R₁
 refine ⟨R₁,R₂,by ring,subset_closure ?_⟩
 refine ⟨le_min x g0,by dsimp [R₂,R₁];linarith [min_le_right b S],kQ,kU,kV,P,hP.1,hP.2,?_,?_,?_,?_⟩
 · exact min_le_left b S
 · dsimp [R₂,R₁]
   by_cases h:b<=S
   · rw [min_eq_left h];linarith
   · push Not at h;rw [min_eq_right (_lo h)];linarith
 · show R₁ + R₂ <= b+j-q
   rw [show R₁ + R₂=S by ring];exact g1
 · show R₁ + R₂ <= v+i-q
   rw [show R₁ + R₂=S by ring];exact g2
end
section
open scoped Classical
noncomputable def qc {A X Y:Type*} [FT X] (K:X->Y->G) (p:A×X->G) : A×Y->G:= fun ay=> ∑ x:X,p (ay.1,x)*K x ay.2
noncomputable def qb {X Y:Type*} [FT X] (K:X->Y->G) (p:X->G):Y->G:= fun y=> ∑ x:X,p x*K x y
noncomputable def qo {U V X Y Z:Type*} [FT U] [FT V] [FT X] [FT Y] [FT Z] (KY:X->Y->G) (KZ:X->Z->G) (a:X->G) (R:U×V×X->G):G:=
 let pX:X->G:=push (fun t:U×V×X=>t.2.2) R
 let pUV:U×V->G:=push (fun t:U×V×X=>(t.1,t.2.1)) R
 let pUX:U×X->G:=push (fun t:U×V×X=>(t.1,t.2.2)) R
 let pVX:V×X->G:=push (fun t:U×V×X=>(t.2.1,t.2.2)) R
 (1/2:G)*o (qb KY pX)+(1/2:G)*o (qb KZ pX) + o pUV-o (qc KY pUX)-o (qc KZ pVX) + ∑ x:X,pX x*a x
lemma j7 {α:Type*} [FT α] {p₁ p₂:α -> G} (b:∀ x,0<=p₁ x) (e:∀ x,0<=p₂ x) {t:G} (h:0<=t) (k:t<=1) : -o (fun x=>(1-t)*p₁ x+t*p₂ x)<= (1-t)*(-o p₁)+t*(-o p₂):=by
 let q:α×Unit->G:=fun x=>p₁ x.1
 let r:α×Unit->G:=fun x=>p₂ x.1
 have i:∀ x,0<=q x:=fun x=>b x.1;have j:∀ x,0<=r x:=fun x=>e x.1;have a:=we i j h k;clear a q r i j;simp only [o,negMulLog,neg_mul,← _sng,neg_neg];rw [_ms,_ms,← _sa]
 refine _sl (fun x _=>?_)
 have v:=Real.convexOn_mul_log.2 (Set.mem_Ici.mpr (b x)) (Set.mem_Ici.mpr (e x)) (by linarith:0<=1-t) h (by ring:(1-t)+t=1)
 simpa [smul_eq_mul] using v
lemma z4 {α β:Type*} [FT α] (f:α -> β) (R₁ R₂:α -> G) (t:G) (b:β) : push f (fun s=>(1-t)*R₁ s+t*R₂ s) b = (1-t)*push f R₁ b+t*push f R₂ b:=by
 simp only [push,_ms,← _sa]
 refine _sr (fun s _=>?_);split_ifs <;> ring
lemma zm {α A X W:Type*} [FT α] [FT A] [FT X] [FT W] (K:X->W->G) (q:α -> G) (b:α -> A×X) : push Prod.snd (qc K (push b q))=qb K (push (fun s=>(b s).2) q):=by
 funext w;dsimp [push,qc,qb];rw [_sp]
 trans ∑ a:A,∑ x:X,push b q (a,x)*K x w
 · refine _sr (fun a _=>?_)
   rw [_ss w]
   · simp only [↓reduceIte];rfl
   · intro w' _ hne;simp [hne]
   · exact _nu
 · rw [_cm]
   refine _sr (fun x _=>?_)
   rw [← _sm];congr 1;have e:push Prod.snd (push b q) x=push (fun s=>(b s).2) q x:= congrFun (T (Prod.snd:A×X->X) b q) x
   change ∑ a:A,push b q (a,x)=push (fun s=>(b s).2) q x
   rw [← e];dsimp [push];rw [_sp]
   refine _sr (fun a _=>?_)
   rw [_ss x]
   · simp only [↓reduceIte]
   · intro x' _ hne;simp [hne]
   · exact _nu
lemma zc {α A X W:Type*} [FT α] [FT X] {K:X->W->G} (hK:∀ x w,0<=K x w) (f:α -> A×X) {q:α -> G} (hq:∀ s,0<=q s) (aw:A×W) : 0<=qc K (push f q) aw:= _sn (fun x _=>_mn (qe hq _) (hK x aw.2))
lemma qag {U V X Y Z:Type*} [FT U] [FT V] [FT X] [FT Y] [FT Z] {KY:X->Y->G} {KZ:X->Z->G} (v:∀ x y,0<=KY x y) (h0:∀ x z,0<=KZ x z) (a:X->G) {R₁ R₂:U×V×X->G} (h1:∀ t,0<=R₁ t) (h2:∀ t,0<=R₂ t) (g4:push (fun t:U×V×X=>(t.1,t.2.1)) R₁ = push (fun t:U×V×X=>(t.1,t.2.1)) R₂) {t:G} (h3:0<=t) (h4:t<=1) :
  let R:=fun s=>(1-t)*R₁ s+t*R₂ s
  qo KY KZ a R<=(1-t)*qo KY KZ a R₁ + t*qo KY KZ a R₂:=by
 intro R
 have h5:push (fun s:U×V×X=>(s.1,s.2.1)) R = push (fun s:U×V×X=>(s.1,s.2.1)) R₁:=by
  funext uv
  dsimp [R]
  rw [z4,← g4];ring
 let h:=qc KY (push (fun s:U×V×X=>(s.1,s.2.2)) R₁)
 let i:=qc KY (push (fun s:U×V×X=>(s.1,s.2.2)) R₂)
 let j:=qc KZ (push (fun s:U×V×X=>(s.2.1,s.2.2)) R₁)
 let k:=qc KZ (push (fun s:U×V×X=>(s.2.1,s.2.2)) R₂)
 have b:qc KY (push (fun s:U×V×X=>(s.1,s.2.2)) R) = fun aw=>(1-t)*h aw+t*i aw:=by
  funext aw;dsimp [qc,h,i,R]
  rw [_ms,_ms,← _sa]
  refine _sr (fun x _=>?_)
  rw [z4];ring
 have e:qc KZ (push (fun s:U×V×X=>(s.2.1,s.2.2)) R) = fun aw=>(1-t)*j aw+t*k aw:=by
  funext aw;dsimp [qc,j,k,R]
  rw [_ms,_ms,← _sa]
  refine _sr (fun x _=>?_)
  rw [z4];ring
 have q:=we (zc v (fun s:U×V×X=>(s.1,s.2.2)) h1) (zc v (fun s:U×V×X=>(s.1,s.2.2)) h2) h3 h4
 have h6:=j7 (zc v (fun s:U×V×X=>(s.1,s.2.2)) h1) (zc v (fun s:U×V×X=>(s.1,s.2.2)) h2) h3 h4
 have r:=we (zc h0 (fun s:U×V×X=>(s.2.1,s.2.2)) h1) (zc h0 (fun s:U×V×X=>(s.2.1,s.2.2)) h2) h3 h4
 have h7:=j7 (zc h0 (fun s:U×V×X=>(s.2.1,s.2.2)) h1) (zc h0 (fun s:U×V×X=>(s.2.1,s.2.2)) h2) h3 h4
 have h8:push Prod.snd (fun aw=>(1-t)*h aw+t*i aw) = qb KY (push (fun s=>s.2.2) R):=by
  rw [← b];exact zm KY R (fun s=>(s.1,s.2.2))
 have h9:push Prod.snd h=qb KY (push (fun s=>s.2.2) R₁):= zm KY R₁ (fun s=>(s.1,s.2.2))
 have g0:push Prod.snd i=qb KY (push (fun s=>s.2.2) R₂):= zm KY R₂ (fun s=>(s.1,s.2.2))
 have g1:push Prod.snd (fun aw=>(1-t)*j aw+t*k aw) = qb KZ (push (fun s=>s.2.2) R):=by
  rw [← e];exact zm KZ R (fun s=>(s.2.1,s.2.2))
 have g2:push Prod.snd j=qb KZ (push (fun s=>s.2.2) R₁):= zm KZ R₁ (fun s=>(s.2.1,s.2.2))
 have g3:push Prod.snd k=qb KZ (push (fun s=>s.2.2) R₂):= zm KZ R₂ (fun s=>(s.2.1,s.2.2))
 dsimp only [h,i,j,k] at b e h8 h9 g0 g1 g2 g3
 dsimp only at q r
 rw [h8,h9,g0,← b] at q
 rw [← b] at h6
 rw [g1,g2,g3,← e] at r
 rw [← e] at h7
 have g5:(∑ x:X,push (fun s=>s.2.2) R x*a x) = (1-t)*(∑ x:X,push (fun s=>s.2.2) R₁ x*a x) +t*(∑ x:X,push (fun s=>s.2.2) R₂ x*a x):=by
  dsimp [R]
  rw [_ms,_ms,← _sa]
  refine _sr (fun x _=>?_)
  rw [z4];ring
 dsimp [qo]
 rw [h5,g5,← g4]
 linarith
lemma jq {ι U V X Y Z:Type*} [FT ι] [FT U] [FT V] [FT X] [FT Y] [FT Z] {KY:X->Y->G} {KZ:X->Z->G} (g4:∀ x y,0<=KY x y) (g5:∀ x z,0<=KZ x z) (a:X->G) {w:ι -> G} (hw:qf w) {Rᵢ:ι -> U×V×X->G} (hRᵢ:∀ i t,0<=Rᵢ i t) (g6:∀ i j,push (fun t:U×V×X=>(t.1,t.2.1)) (Rᵢ i) = push (fun t:U×V×X=>(t.1,t.2.1)) (Rᵢ j)) : ∃ i:ι,w i>0/\ qo KY KZ a (fun t=> ∑ j,w j*Rᵢ j t)<=qo KY KZ a (Rᵢ i):=by
 have h8:∀ (s:Finset ι),(0 < ∑ j ∈ s,w j)->
    let W:=∑ j ∈ s,w j
    qo KY KZ a (fun t=> ∑ j ∈ s,(w j/W)*Rᵢ j t)<=
    ∑ j ∈ s,(w j/W)*qo KY KZ a (Rᵢ j):=by
  intro s
  induction s using Finset.induction_on with
  | empty=>intro h;simp at h
  | @insert k s hks ih=>
    intro hpos;rw [Finset.sum_insert hks] at hpos ⊢;set q:=∑ j ∈ s,w j;set W:=w k+q
    by_cases hWs0:q=0
    · have r:0<w k:=(by linarith);have h1:W=w k:=by dsimp [W];linarith
      have h2:∀ j ∈ s,w j=0:=fun j hj=>
       _la (by
         have k1:=Finset.single_le_sum (fun i _=>hw.1 i) hj;linarith) (hw.1 j)
      have h3:(fun t=>(w k/W)*Rᵢ k t + ∑ j ∈ s,(w j/W)*Rᵢ j t)=Rᵢ k:=by
       funext t;rw [_sz (fun j hj=> by simp [h2 j hj]),_az,h1,_ds (_ng r),_om]
      have h0:(w k/W)*qo KY KZ a (Rᵢ k) + ∑ j ∈ s,(w j/W)*qo KY KZ a (Rᵢ j) = qo KY KZ a (Rᵢ k):=by
       rw [_sz (fun j hj=> by simp [h2 j hj]),_az,h1,_ds (_ng r),_om]
      simp only [Finset.sum_insert hks];rw [h3,h0]
    · have b:0<q:= _lln (_sn (fun j _=>hw.1 j)) (Ne.symm hWs0);have e:0<W:=hpos
      let v:U×V×X->G:=fun t=> ∑ j ∈ s,(w j/q)*Rᵢ j t
      have h4:∀ t,0<=v t:=fun t=>
       _sn (fun j _=>_mn (_dn (hw.1 j) (_lo b)) (hRᵢ j t))
      have h9:push (fun t:U×V×X=>(t.1,t.2.1)) (Rᵢ k) = push (fun t:U×V×X=>(t.1,t.2.1)) v:=by
       funext uv;simp only [push,v]
       have:(∑ t:U×V×X,if (t.1,t.2.1)=uv then ∑ j ∈ s,(w j/q)*Rᵢ j t else 0) = ∑ j ∈ s,(w j/q)*push (fun t:U×V×X=>(t.1,t.2.1)) (Rᵢ j) uv:=by
         trans ∑ t:U×V×X,∑ j ∈ s,(w j/q)*(if (t.1,t.2.1)=uv then Rᵢ j t else 0)
         · refine _sr (fun t _=>?_)
           split_ifs <;> simp
         · rw [_cm]
           refine _sr (fun j _=>?_)
           dsimp [push];rw [_ms]
           refine _sr (fun t _=>?_);split_ifs <;> rfl
       rw [this];have h5:∀ j ∈ s,push (fun t:U×V×X=>(t.1,t.2.1)) (Rᵢ j) uv = push (fun t:U×V×X=>(t.1,t.2.1)) (Rᵢ k) uv:=fun j _=>congrFun (g6 j k) uv
       trans ∑ j ∈ s,(w j/q)*push (fun t:U×V×X=>(t.1,t.2.1)) (Rᵢ k) uv
       · rw [← _sm,← _sd,_ds (_ng b),_om];rfl
       · symm;exact _sr (fun j hj=> by rw [h5 j hj])
      let t:=q/W
      have g7:0<=t:=_dn (_lo b) (_lo e);have g8:t<=1:=(div_le_one e).mpr (by dsimp [W];linarith [hw.1 k])
      have h7:1-t=w k/W:=by
       have h6:W=w k+q:=rfl;dsimp [t];rw [one_sub_div (_ng e),h6];congr 1;ring
      have h3:(fun x=>(w k/W)*Rᵢ k x + ∑ j ∈ s,(w j/W)*Rᵢ j x) = fun x=>(1-t)*Rᵢ k x+t*v x:=by
       funext x;rw [h7];congr 1;dsimp [t,v];rw [_ms]
       refine _sr (fun j _=>?_)
       field_simp [_ng b,_ng e]
      simp only [Finset.sum_insert hks];rw [h3];have g0:=qag g4 g5 a (hRᵢ k) h4 h9 g7 g8;have k2:=ih b
      calc
       (qo KY KZ a (fun x=>(1-t)*Rᵢ k x+t*v x)) ≤ (1-t)*qo KY KZ a (Rᵢ k)+t*qo KY KZ a v:=g0
       _<=(1-t)*qo KY KZ a (Rᵢ k)+t * ∑ j ∈ s,(w j/q)*qo KY KZ a (Rᵢ j):=by
           gcongr
       _ = (w k/W)*qo KY KZ a (Rᵢ k) + ∑ j ∈ s,(w j/W)*qo KY KZ a (Rᵢ j):=by
           rw [h7,_ms];congr 1
           refine _sr (fun j _=>?_)
           dsimp [t];field_simp [_ng b,_ng e]
 have g2:=h8 Finset.univ (by rw [hw.2];norm_num)
 simp only [hw.2,div_one] at g2
 by_contra hno
 push Not at hno
 have g9:∑ j:ι,w j*qo KY KZ a (Rᵢ j) < ∑ j:ι,w j*qo KY KZ a (fun t=> ∑ m,w m*Rᵢ m t):=by
  have k0:∃ j:ι,0<w j:=by
    by_contra hall;push Not at hall
    have:∑ j:ι,w j=0:=_sz (fun j _=>_la (hall j) (hw.1 j));linarith [hw.2]
  obtain ⟨j₀,g3⟩:=k0
  refine Finset.sum_lt_sum (fun j _=>?_) ⟨j₀,_mu j₀,?_⟩
  · by_cases hj:w j=0
    · simp [hj]
    · have g1:0<w j:=_lln (hw.1 j) (Ne.symm hj);exact _ml (_lo (hno j g1)) (hw.1 j)
  · exact mul_lt_mul_of_pos_left (hno j₀ g3) g3
 rw [← _sm,hw.2,_om] at g9;linarith
noncomputable def q4 {U V X:Type*} (p:U×V->G) (f:U×V->X):U×V×X->G:= fun t=> if f (t.1,t.2.1)=t.2.2 then p (t.1,t.2.1) else 0
lemma qaz {U V X:Type*} [FT U] [FT V] [FT X] {p:U×V->G} (hp:qf p) (f:U×V->X):qf (q4 p f):=by
 refine ⟨fun t=> by dsimp [q4];split_ifs <;> [exact hp.1 _;exact le_rfl],?_⟩
 rw [_sp]
 trans ∑ u:U,∑ v:V,p (u,v)
 · refine _sr (fun u _=>?_)
   rw [_sp]
   refine _sr (fun v _=>?_)
   simp [q4]
 · rw [← _sp];exact hp.2
theorem qbb {U V X Y Z:Type*} [FT U] [FT V] [FT X] [FT Y] [FT Z] [Nonempty X] {KY:X->Y->G} {KZ:X->Z->G} (g8:∀ x y,0<=KY x y) (g9:∀ x z,0<=KZ x z) (a:X->G) (S:Finset X) {R:U×V×X->G} (hR:qf R) (h9:∀ u v x,x ∉ S->R (u,v,x)=0) : ∃ (p:U×V->G) (f:U×V->X), qf p/\ (∀ uv,0<p uv->f uv ∈ S)/\ qo KY KZ a R<=qo KY KZ a (q4 p f):=by
 let nonDet (Q:U×V×X->G):Finset (U×V):=
  Finset.univ.filter (fun uv=> ¬ ∃ i:X,∀ x,x≠i->Q (uv.1,uv.2,x)=0)
 have g0:∀ (n:ℕ) (Q:U×V×X->G),qf Q-> (∀ u v x,x ∉ S->Q (u,v,x)=0)->(nonDet Q).card<=n-> ∃ (p:U×V->G) (f:U×V->X),qf p/\(∀ uv,0<p uv->f uv ∈ S)/\ qo KY KZ a Q<=qo KY KZ a (q4 p f):=by
  intro n
  induction n with
  | zero=>
   intro Q hQ hQs hcard;have g5:nonDet Q=∅:=Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
   have h7:∀ uv:U×V,∃ i:X,∀ x,x≠i->Q (uv.1,uv.2,x)=0:=by
     intro uv
     by_contra h
     have:uv ∈ nonDet Q:=Finset.mem_filter.mpr ⟨_mu _,h⟩;rw [g5] at this;exact Finset.notMem_empty uv this
   let p:U×V->G:=push (fun t:U×V×X=>(t.1,t.2.1)) Q
   let f:U×V->X:=fun uv=>Classical.choose (h7 uv)
   have hf:∀ uv x,x≠f uv->Q (uv.1,uv.2,x)=0:= fun uv=>Classical.choose_spec (h7 uv)
   have r:Q=q4 p f:=by
     funext ⟨u,v,x⟩;dsimp [q4,p]
     by_cases hx:f (u,v)=x
     · rw [if_pos hx];simp only [push,_sp]
       trans ∑ x':X,Q (u,v,x')
       · rw [_ss x]
         · intro x' _ j;exact hf (u,v) x' (by rw [hx];exact j)
         · exact _nu
       · symm
         rw [_ss u]
         · rw [_ss v]
           · simp
           · intro v' _ j;refine _sz (fun x' _=>?_)
             have:(u,v')≠(u,v):=fun h=>j (Prod.mk.inj h).2;simp [this]
           · exact _nu
         · intro u' _ j;refine _sz (fun v' _=>_sz (fun x' _=>?_))
           have:(u',v')≠(u,v):=fun h=>j (Prod.mk.inj h).1;simp [this]
         · exact _nu
     · rw [if_neg hx];exact hf (u,v) x (Ne.symm hx)
   refine ⟨p,f,qk hQ,?_,by rw [r]⟩
   intro uv hpuv
   by_contra hnotS
   have h0:Q (uv.1,uv.2,f uv)=0:=hQs uv.1 uv.2 (f uv) hnotS
   have u0:p uv=Q (uv.1,uv.2,f uv):=by
     have:=congrFun r (uv.1,uv.2,f uv)
     simpa [q4] using this.symm
   linarith
  | succ n ih=>
   intro Q hQ hQs hcard
   by_cases h0:(nonDet Q).card=0
   · exact ih Q hQ hQs (by omega)
   · obtain ⟨b,h8⟩:=Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
     let p₀:G:=∑ x:X,Q (b.1,b.2,x)
     have e:0<p₀:=by
       have k0:=(Finset.mem_filter.mp h8).2
       by_contra h5;push Not at h5
       have g7:p₀=0:=_la h5 (_sn (fun x _=>hQ.1 _))
       have g1:∀ x:X,Q (b.1,b.2,x)=0:=fun x=>
         _la (by
           have:=Finset.single_le_sum (fun x' _=>hQ.1 (b.1,b.2,x')) (_mu x);linarith) (hQ.1 _)
       exact k0 ⟨Classical.arbitrary X,fun x _=>g1 x⟩
     let w:X->G:=fun i=>Q (b.1,b.2,i)/p₀
     have hw:qf w:= ⟨fun i=>_dn (hQ.1 _) (_lo e),by dsimp [w];rw [← _sd,_ds (_ng e)]⟩
     let Qᵢ:X->U×V×X->G:=fun i t=>
       if (t.1,t.2.1)=b then (if t.2.2=i then p₀ else 0) else Q t
     have hQᵢ_nn:∀ i t,0<=Qᵢ i t:=fun i t=> by
       dsimp [Qᵢ];split_ifs <;> [exact _lo e;exact le_rfl;exact hQ.1 t]
     have hQᵢ_UV:∀ i x₁,push (fun t:U×V×X=>(t.1,t.2.1)) (Qᵢ i) = push (fun t:U×V×X=>(t.1,t.2.1)) (Qᵢ x₁):=by
       intro i x₁;funext uv;simp only [push,Qᵢ,_sp]
       refine _sr (fun u _=>_sr (fun v _=>?_))
       by_cases k:(u,v)=b
       · by_cases h2:(u,v)=uv
         · simp_rw [if_pos k,if_pos h2];rw [Finset.sum_ite_eq',Finset.sum_ite_eq'];simp
         · simp_rw [if_pos k,if_neg h2]
       · simp_rw [if_neg k]
     have h3:Q=fun t=> ∑ i:X,w i*Qᵢ i t:=by
       funext ⟨u,v,x⟩;dsimp [Qᵢ,w]
       by_cases k:(u,v)=b
       · simp_rw [if_pos k]
         have:(∑ i:X,(Q (b.1,b.2,i)/p₀)*(if x=i then p₀ else 0)) = Q (b.1,b.2,x):=by
           rw [_ss x]
           · simp [div_mul_cancel₀ _ (_ng e)]
           · intro i _ j;simp [Ne.symm j]
           · exact _nu
         rw [this];have g2:u=b.1:=congrArg Prod.fst k;have g3:v=b.2:=congrArg Prod.snd k;rw [g2,g3]
       · simp_rw [if_neg k];rw [← _sm,← _sd,_ds (_ng e),_om]
     obtain ⟨i,u1,h5⟩:=jq g8 g9 a hw hQᵢ_nn hQᵢ_UV;rw [← h3] at h5
     have hQᵢ_pmf:qf (Qᵢ i):=by
       refine ⟨hQᵢ_nn i,?_⟩
       have h4:∑ t:U×V×X,Qᵢ i t=∑ t:U×V×X,Q t:=by
         rw [← wd (fun t:U×V×X=>(t.1,t.2.1)) (Qᵢ i),← wd (fun t:U×V×X=>(t.1,t.2.1)) Q]
         refine _sr (fun uv _=>?_)
         simp only [push,Qᵢ,_sp]
         refine _sr (fun u _=>_sr (fun v _=>?_))
         by_cases k:(u,v)=b
         · by_cases h2:(u,v)=uv
           · simp_rw [if_pos k,if_pos h2];rw [Finset.sum_ite_eq'];simp only [_mu,↓reduceIte];have g2:u=b.1:=congrArg Prod.fst k;have g3:v=b.2:=congrArg Prod.snd k;dsimp [p₀];rw [g2,g3]
           · simp_rw [if_pos k,if_neg h2]
         · simp_rw [if_neg k];exact _sr (fun _ _=> by split_ifs <;> rfl)
       rw [h4,hQ.2]
     have g4:i ∈ S:=by
       by_contra hnot
       have k1:Q (b.1,b.2,i)=0:=hQs b.1 b.2 i hnot;have:w i=0:=(by dsimp [w];simp [k1]);linarith
     have hQᵢ_supp:∀ u v x,x ∉ S->Qᵢ i (u,v,x)=0:=by
       intro u v x hx;dsimp [Qᵢ]
       split_ifs with k h2
       · subst h2;exact _ab g4 hx
       · rfl
       · exact hQs u v x hx
     have g6:nonDet (Qᵢ i) ⊆ (nonDet Q).erase b:=by
       intro uv huv;have q:=(Finset.mem_filter.mp huv).2
       have j:uv≠b:=by
         intro heq;subst heq;exact q ⟨i,fun x hx=> by dsimp [Qᵢ];simp [hx]⟩
       refine Finset.mem_erase.mpr ⟨j,Finset.mem_filter.mpr ⟨_mu _,?_⟩⟩
       intro ⟨y,hy⟩
       exact q ⟨y,fun x hx=> by
         have:=hy x hx;dsimp [Qᵢ];rw [if_neg j];exact this⟩
     have h6:(nonDet (Qᵢ i)).card<=n:=by
       have k:=Finset.card_le_card g6;rw [Finset.card_erase_of_mem h8] at k;omega
     obtain ⟨p,f,hp,k2,k3⟩:=ih (Qᵢ i) hQᵢ_pmf hQᵢ_supp h6;exact ⟨p,f,hp,k2,_lt h5 k3⟩
 exact g0 (nonDet R).card R hR h9 le_rfl
lemma qbc {U V X Y Z:Type*} [FT U] [FT V] [FT X] [FT Y] [FT Z] (KY:X->Y->G) (KZ:X->Z->G) (a:X->G) : Continuous (qo (U:=U) (V:=V) KY KZ a):=by
 have b:∀ x:X,Continuous (fun q:U×V×X->G=>push (fun t:U×V×X=>t.2.2) q x):=fun x=>
  continuous_finsetSum _ (fun t _=> by split_ifs <;> [exact continuous_apply t;exact continuous_const])
 have e:∀ uv:U×V,Continuous (fun q:U×V×X->G=>push (fun t:U×V×X=>(t.1,t.2.1)) q uv):=fun uv=>
  continuous_finsetSum _ (fun t _=> by split_ifs <;> [exact continuous_apply t;exact continuous_const])
 have h:∀ ux:U×X,Continuous (fun q:U×V×X->G=>push (fun t:U×V×X=>(t.1,t.2.2)) q ux):=fun ux=>
  continuous_finsetSum _ (fun t _=> by split_ifs <;> [exact continuous_apply t;exact continuous_const])
 have i:∀ vx:V×X,Continuous (fun q:U×V×X->G=>push (fun t:U×V×X=>(t.2.1,t.2.2)) q vx):=fun vx=>
  continuous_finsetSum _ (fun t _=> by split_ifs <;> [exact continuous_apply t;exact continuous_const])
 have v:Continuous (fun q:U×V×X->G=>o (qb KY (push (fun t=>t.2.2) q))):= continuous_finsetSum _ (fun y _=>Real.continuous_negMulLog.comp (continuous_finsetSum _ (fun x _=>(b x).mul continuous_const)));have hZ:Continuous (fun q:U×V×X->G=>o (qb KZ (push (fun t=>t.2.2) q))):= continuous_finsetSum _ (fun z _=>Real.continuous_negMulLog.comp (continuous_finsetSum _ (fun x _=>(b x).mul continuous_const)));have j:Continuous (fun q:U×V×X->G=>o (push (fun t:U×V×X=>(t.1,t.2.1)) q)):= continuous_finsetSum _ (fun uv _=>Real.continuous_negMulLog.comp (e uv));have k:Continuous (fun q:U×V×X->G=>o (qc KY (push (fun t:U×V×X=>(t.1,t.2.2)) q))):= continuous_finsetSum _ (fun uy _=>Real.continuous_negMulLog.comp (continuous_finsetSum _ (fun x _=>(h (uy.1,x)).mul continuous_const)));have r:Continuous (fun q:U×V×X->G=>o (qc KZ (push (fun t:U×V×X=>(t.2.1,t.2.2)) q))):= continuous_finsetSum _ (fun vz _=>Real.continuous_negMulLog.comp (continuous_finsetSum _ (fun x _=>(i (vz.1,x)).mul continuous_const)));have ha:Continuous (fun q:U×V×X->G=> ∑ x:X,push (fun t:U×V×X=>t.2.2) q x*a x):= continuous_finsetSum _ (fun x _=>(b x).mul continuous_const);unfold qo;exact (((((continuous_const.mul v).add (continuous_const.mul hZ)).add j).sub k).sub r).add ha
lemma x5 {kU kV:ℕ} {X Y Z:Type*} [FT X] [FT Y] [FT Z] (KY:X->Y->G) (KZ:X->Z->G) (a:X->G) {P:Fin (kU+1)×Fin kV×X->G} (hP:qf P) (u₀:Fin (kU+1)) (e:∀ v x,P (u₀,v,x)=0) :
  let P':Fin kU×Fin kV×X->G:=fun t=>P (u₀.succAbove t.1,t.2.1,t.2.2)
  qf P' /\
  (∀ u v x,P' (u,v,x)=P (u₀.succAbove u,v,x))/\
  qo KY KZ a P'=qo KY KZ a P:=by
 intro P'
 have b:∀ (g:Fin (kU+1)->G),g u₀=0-> ∑ u:Fin kU,g (u₀.succAbove u)=∑ u:Fin (kU+1),g u:=by
  intro g hg
  rw [← zero_add (∑ u:Fin kU,g (u₀.succAbove u)),← hg,Fin.sum_univ_succAbove g u₀]
 have i:qf P':=by
  refine ⟨fun t=>hP.1 _,?_⟩
  rw [_sp]
  have:=b (fun u=> ∑ t:Fin kV×X,P (u,t)) (_sz (fun t _=>e t.1 t.2))
  rw [this,← _sp];exact hP.2
 refine ⟨i,fun _ _ _=>rfl,?_⟩
 have h3:push (fun t:Fin kU×Fin kV×X=>t.2.2) P' = push (fun t:Fin (kU+1)×Fin kV×X=>t.2.2) P:=by
  funext x
  simp only [push,P',_sp]
  convert b (fun u=> ∑ v:Fin kV,∑ x':X,if x'=x then P (u,v,x') else 0) (_sz (fun v _=>_sz (fun x' _=> by simp [e v x'])))
 have z:push (fun t:Fin kU×Fin kV×X=>(t.2.1,t.2.2)) P' = push (fun t:Fin (kU+1)×Fin kV×X=>(t.2.1,t.2.2)) P:=by
  funext vx
  simp only [push,P',_sp]
  convert b (fun u=> ∑ v:Fin kV,∑ x':X,if (v,x')=vx then P (u,v,x') else 0) (_sz (fun v _=>_sz (fun x' _=> by simp [e v x'])))
 have h1:o (push (fun t:Fin kU×Fin kV×X=>(t.1,t.2.1)) P') = o (push (fun t:Fin (kU+1)×Fin kV×X=>(t.1,t.2.1)) P):=by
  have j:∀ (u:Fin kU) (v:Fin kV),push (fun t:Fin kU×Fin kV×X=>(t.1,t.2.1)) P' (u,v) = push (fun t:Fin (kU+1)×Fin kV×X=>(t.1,t.2.1)) P (u₀.succAbove u,v):=by
    intro u v;simp only [push,P',_sp]
    trans ∑ x:X,P (u₀.succAbove u,v,x)
    · rw [_ss u]
      · rw [_ss v]
        · simp
        · intro v' _ hne;refine _sz (fun x _=>?_)
          have:(u,v')≠(u,v):=fun h=>hne (Prod.mk.inj h).2;simp [this]
        · exact _nu
      · intro u' _ hne;refine _sz (fun v' _=>_sz (fun x _=>?_))
        have:(u',v')≠(u,v):=fun h=>hne (Prod.mk.inj h).1;simp [this]
      · exact _nu
    · symm
      rw [_ss (u₀.succAbove u)]
      · rw [_ss v]
        · simp
        · intro v' _ hne;refine _sz (fun x _=>?_)
          have:(u₀.succAbove u,v')≠(u₀.succAbove u,v):=fun h=>hne (Prod.mk.inj h).2;simp [this]
        · exact _nu
      · intro u' _ hne;refine _sz (fun v' _=>_sz (fun x _=>?_))
        have:(u',v')≠(u₀.succAbove u,v):=fun h=>hne (Prod.mk.inj h).1;simp [this]
      · exact _nu
  dsimp [o]
  rw [_sp,_sp]
  let q:Fin (kU+1)×Fin kV×X->Fin (kU+1)×Fin kV:=fun t=>(t.1,t.2.1)
  trans ∑ u:Fin kU,∑ v:Fin kV,negMulLog (push q P (u₀.succAbove u,v))
  · refine _sr (fun u _=>_sr (fun v _=> by rw [j u v]))
  · refine b (fun u=> ∑ v:Fin kV,negMulLog (push q P (u,v))) ?_
    refine _sz (fun v _=>?_)
    have h0:push q P (u₀,v)=0:=by
      simp only [push,q,_sp]
      refine _sz (fun u' _=>_sz (fun v' _=>_sz (fun x _=>?_)))
      split_ifs with h
      · have r:=(Prod.mk.inj h).1;subst r;exact e v' x
      · rfl
    simp [h0]
 have h2:o (qc KY (push (fun t:Fin kU×Fin kV×X=>(t.1,t.2.2)) P')) = o (qc KY (push (fun t:Fin (kU+1)×Fin kV×X=>(t.1,t.2.2)) P)):=by
  have j:∀ (u:Fin kU) (x:X),push (fun t:Fin kU×Fin kV×X=>(t.1,t.2.2)) P' (u,x) = push (fun t:Fin (kU+1)×Fin kV×X=>(t.1,t.2.2)) P (u₀.succAbove u,x):=by
    intro u x;simp only [push,P',_sp]
    trans ∑ v:Fin kV,P (u₀.succAbove u,v,x)
    · rw [_ss u]
      · refine _sr (fun v _=>?_)
        rw [_ss x]
        · simp
        · intro x' _ hne;have:(u,x')≠(u,x):=fun h=>hne (Prod.mk.inj h).2;simp [this]
        · exact _nu
      · intro u' _ hne;refine _sz (fun v _=>_sz (fun x' _=>?_))
        have:(u',x')≠(u,x):=fun h=>hne (Prod.mk.inj h).1;simp [this]
      · exact _nu
    · symm
      rw [_ss (u₀.succAbove u)]
      · refine _sr (fun v _=>?_)
        rw [_ss x]
        · simp
        · intro x' _ hne;have:(u₀.succAbove u,x')≠(u₀.succAbove u,x):=fun h=>hne (Prod.mk.inj h).2;simp [this]
        · exact _nu
      · intro u' _ hne;refine _sz (fun v _=>_sz (fun x' _=>?_))
        have:(u',x')≠(u₀.succAbove u,x):=fun h=>hne (Prod.mk.inj h).1;simp [this]
      · exact _nu
  have h4:∀ (u:Fin kU) (y:Y),qc KY (push (fun t:Fin kU×Fin kV×X=>(t.1,t.2.2)) P') (u,y) = qc KY (push (fun t:Fin (kU+1)×Fin kV×X=>(t.1,t.2.2)) P) (u₀.succAbove u,y):=by
    intro u y;simp only [qc,j]
  dsimp [o]
  rw [_sp,_sp]
  let k:Fin (kU+1)×Fin kV×X->Fin (kU+1)×X:=fun t=>(t.1,t.2.2)
  trans ∑ u:Fin kU,∑ y:Y,negMulLog (qc KY (push k P) (u₀.succAbove u,y))
  · refine _sr (fun u _=>_sr (fun y _=> by rw [h4 u y]))
  · refine b (fun u=> ∑ y:Y,negMulLog (qc KY (push k P) (u,y))) ?_
    refine _sz (fun y _=>?_)
    have h0:qc KY (push k P) (u₀,y)=0:=by
      refine _sz (fun x _=>?_)
      have h5:push k P (u₀,x)=0:=by
        simp only [push,k,_sp]
        refine _sz (fun u' _=>_sz (fun v _=>_sz (fun x' _=>?_)))
        split_ifs with h
        · have r:=(Prod.mk.inj h).1;subst r;exact e v x'
        · rfl
      simp [h5]
    simp [h0]
 dsimp [qo]
 rw [h3,z,h1,h2]
lemma xq {U V X Y Z:Type*} [FT U] [FT V] [FT X] [FT Y] [FT Z] (KY:X->Y->G) (KZ:X->Z->G) (a:X->G) (R:U×V×X->G) : qo KZ KY a (fun t:V×U×X=>R (t.2.1,t.1,t.2.2))=qo KY KZ a R:=by
 let b:V×U×X->G:=fun t=>R (t.2.1,t.1,t.2.2)
 let e:(U×V×X) ≃ (V×U×X):=
  { toFun:=fun t=>(t.2.1,t.1,t.2.2)
    invFun:=fun t=>(t.2.1,t.1,t.2.2)
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl }
 have q:push (fun t:V×U×X=>t.2.2) b=push (fun t:U×V×X=>t.2.2) R:=by
  funext x;simp only [push,b];exact _fse e.symm _ _ (fun _=>rfl)
 have i:push (fun t:V×U×X=>(t.1,t.2.2)) b = push (fun t:U×V×X=>(t.2.1,t.2.2)) R:=by
  funext vx;simp only [push,b];exact _fse e.symm _ _ (fun ⟨_,_,_⟩=> by simp [e])
 have j:push (fun t:V×U×X=>(t.2.1,t.2.2)) b = push (fun t:U×V×X=>(t.1,t.2.2)) R:=by
  funext ux;simp only [push,b];exact _fse e.symm _ _ (fun ⟨_,_,_⟩=> by simp [e])
 have k:o (push (fun t:V×U×X=>(t.1,t.2.1)) b) = o (push (fun t:U×V×X=>(t.1,t.2.1)) R):=by
  have:push (fun t:V×U×X=>(t.1,t.2.1)) b = push (_epc U V) (push (fun t:U×V×X=>(t.1,t.2.1)) R):=by
    funext vu;rw [T];simp only [push,b];exact _fse e.symm _ _ (fun ⟨_,_,_⟩=> by simp [e];split_ifs with h <;> simp [h])
  rw [this,qa]
 dsimp [qo];rw [q,i,j,k];ring
lemma jo {U V X Y:Type*} [FT U] [FT V] [FT X] [FT Y] (KY:X->Y->G) (i:∀ x y,0<=KY x y) (e:∀ x,∑ y:Y,KY x y=1) {P:U×V×X->G} (hP:∀ t,0<=P t) (φU:U->G) {ε:G} (hε:∀ u,0<=1 + ε * φU u) :
  let Pε:U×V×X->G:=fun t=>P t*(1 + ε * φU t.1)
  o (push (fun t=>(t.1,t.2.1)) Pε)-o (qc KY (push (fun t=>(t.1,t.2.2)) Pε)) =
  ∑ u:U,(1 + ε * φU u) *(∑ v:V,negMulLog (push (fun t=>(t.1,t.2.1)) P (u,v)) -∑ y:Y,negMulLog (qc KY (push (fun t=>(t.1,t.2.2)) P) (u,y))):=by
 intro Pε
 have q:∀ u v,push (fun t=>(t.1,t.2.1)) Pε (u,v) = (1 + ε * φU u)*push (fun t=>(t.1,t.2.1)) P (u,v):=by
  intro u v;simp only [push,Pε,_ms]
  refine _sr (fun t _=>?_)
  split_ifs with h
  · have:t.1=u:=(Prod.mk.inj h).1;rw [this];ring
  · ring
 have r:∀ u y,qc KY (push (fun t=>(t.1,t.2.2)) Pε) (u,y) = (1 + ε * φU u)*qc KY (push (fun t=>(t.1,t.2.2)) P) (u,y):=by
  intro u y
  have z:∀ x,push (fun t=>(t.1,t.2.2)) Pε (u,x) = (1 + ε * φU u)*push (fun t=>(t.1,t.2.2)) P (u,x):=by
    intro x;simp only [push,Pε,_ms]
    refine _sr (fun t _=>?_)
    split_ifs with h
    · have:t.1=u:=(Prod.mk.inj h).1;rw [this];ring
    · ring
  simp only [qc,z,_ms]
  refine _sr (fun x _=> by ring)
 have b:∀ u:U,(∑ v:V,push (fun t=>(t.1,t.2.1)) P (u,v)) = ∑ y:Y,qc KY (push (fun t=>(t.1,t.2.2)) P) (u,y):=by
  intro u
  have h1:∑ v:V,push (fun t=>(t.1,t.2.1)) P (u,v) = ∑ v:V,∑ x:X,P (u,v,x):=by
    refine _sr (fun v _=>?_)
    simp only [push,_sp];rw [_ss u]
    · rw [_ss v]
      · simp
      · intro v' _ hne;refine _sz (fun x _=>?_)
        have:(u,v')≠(u,v):=fun h=>hne (Prod.mk.inj h).2;simp [this]
      · exact _nu
    · intro u' _ hne;refine _sz (fun v' _=>_sz (fun x _=>?_))
      have:(u',v')≠(u,v):=fun h=>hne (Prod.mk.inj h).1;simp [this]
    · exact _nu
  have h2:∑ y:Y,qc KY (push (fun t=>(t.1,t.2.2)) P) (u,y) = ∑ v:V,∑ x:X,P (u,v,x):=by
    simp only [qc];rw [_cm]
    trans ∑ x:X,push (fun t=>(t.1,t.2.2)) P (u,x)
    · refine _sr (fun x _=>?_)
      rw [← _ms,e x,_mo]
    · trans ∑ x:X,∑ v:V,P (u,v,x)
      · refine _sr (fun x _=>?_)
        simp only [push,_sp];rw [_ss u]
        · refine _sr (fun v _=>?_)
          rw [_ss x]
          · simp
          · intro x' _ hne;have:(u,x')≠(u,x):=fun h=>hne (Prod.mk.inj h).2;simp [this]
          · exact _nu
        · intro u' _ hne;refine _sz (fun v _=>_sz (fun x' _=>?_))
          have:(u',x')≠(u,x):=fun h=>hne (Prod.mk.inj h).1;simp [this]
        · exact _nu
      · rw [_cm]
  rw [h1,h2]
 simp only [o,_sp,← _ssb]
 refine _sr (fun u _=>?_)
 simp_rw [q,r]
 set c:=1 + ε * φU u
 have hc:0<=c:=hε u
 have a:∀ (s:G),0<=s-> negMulLog (c*s)=c*negMulLog s+s*negMulLog c:=by
  intro s hs
  simp only [negMulLog]
  by_cases hc0:c=0
  · simp [hc0]
  · by_cases hs0:s=0
    · simp [hs0]
    · rw [_lm hc0 hs0];ring
 have j:∑ v:V,negMulLog (c*push (fun t=>(t.1,t.2.1)) P (u,v)) = c * ∑ v:V,negMulLog (push (fun t=>(t.1,t.2.1)) P (u,v)) +(∑ v:V,push (fun t=>(t.1,t.2.1)) P (u,v))*negMulLog c:=by
  rw [_ms,_sm,← _sa]
  exact _sr (fun v _=>a _ (qe hP _))
 have k:∑ y:Y,negMulLog (c*qc KY (push (fun t=>(t.1,t.2.2)) P) (u,y)) = c * ∑ y:Y,negMulLog (qc KY (push (fun t=>(t.1,t.2.2)) P) (u,y)) +(∑ y:Y,qc KY (push (fun t=>(t.1,t.2.2)) P) (u,y))*negMulLog c:=by
  rw [_ms,_sm,← _sa]
  exact _sr (fun y _=>
    a _ (_sn (fun x _=>_mn (qe hP _) (i x y))))
 rw [j,k,b u];ring
theorem k7 {X Y Z:Type*} [FT X] [FT Y] [FT Z] {KY:X->Y->G} {KZ:X->Z->G} (u6:∀ x y,0<=KY x y) (a8:∀ x,∑ y:Y,KY x y=1) (u7:∀ x z,0<=KZ x z) (a9:∀ x,∑ z:Z,KZ x z=1) (a:X->G) (S:Finset X) : ∀ (m kU kV:ℕ),kU+kV<=m-> ∀ (R:Fin kU×Fin kV×X->G),qf R->(∀ u v x,x ∉ S->R (u,v,x)=0)-> ∃ (kU' kV':ℕ) (R':Fin kU'×Fin kV'×X->G), 1<=kU' /\ 1<=kV' /\ kU' + kV' <= S.card+1/\ qf R' /\ (∀ u v x,x ∉ S->R' (u,v,x)=0)/\ qo KY KZ a R<=qo KY KZ a R':=by
 intro m
 induction m with
 | zero=>
  intro kU kV hle R hR _;have b0:kU=0:=(by omega);subst b0
  have:∑ t:Fin 0×Fin kV×X,R t=0:=(by simp);linarith [hR.2]
 | succ m ih=>
  intro kU kV hle R hR hRs
  have b1:1<=kU:=by
    by_contra h;push Not at h
    have b0:kU=0:=(by omega);subst b0;have:∑ t:Fin 0×Fin kV×X,R t=0:=(by simp);linarith [hR.2]
  have b2:1<=kV:=by
    by_contra h;push Not at h
    have h19:kV=0:=(by omega);subst h19;have:∑ t:Fin kU×Fin 0×X,R t=0:=(by simp);linarith [hR.2]
  by_cases hdone:kU+kV<=S.card+1
  · exact ⟨kU,kV,R,b1,b2,hdone,hR,hRs,le_rfl⟩
  · push Not at hdone
    let Δ:Set (Fin kU×Fin kV×X->G):=
      {Q | (∀ t,0<=Q t)/\(∑ t,Q t=1)/\(∀ u v x,x ∉ S->Q (u,v,x)=0)}
    have hΔ_closed:IsClosed Δ:=by
      have hc1:IsClosed {Q:Fin kU×Fin kV×X->G | ∀ t,0<=Q t}:=by
        have:{Q:Fin kU×Fin kV×X->G | ∀ t,0<=Q t} = ⋂ t:Fin kU×Fin kV×X,{Q | (0:G)<=Q t}:=(by ext Q;simp);rw [this]
        exact isClosed_iInter (fun t=>isClosed_le continuous_const (continuous_apply t))
      have hc2:IsClosed {Q:Fin kU×Fin kV×X->G | ∑ t,Q t=1}:= isClosed_eq (continuous_finsetSum _ (fun t _=>continuous_apply t)) continuous_const
      have hc3:IsClosed {Q:Fin kU×Fin kV×X->G | ∀ u v x,x ∉ S->Q (u,v,x)=0}:=by
        have:{Q:Fin kU×Fin kV×X->G | ∀ u v x,x ∉ S->Q (u,v,x)=0} = ⋂ u:Fin kU,⋂ v:Fin kV,⋂ x:X,⋂ _:x ∉ S,{Q | Q (u,v,x)=0}:=by
          ext Q;simp
        rw [this]
        exact isClosed_iInter (fun u=>isClosed_iInter (fun v=>isClosed_iInter (fun x=>
          isClosed_iInter (fun _=>isClosed_eq (continuous_apply (u,v,x)) continuous_const))))
      exact hc1.inter (hc2.inter hc3)
    have hΔ_bdd:Δ ⊆ Set.pi Set.univ (fun _=>Set.Icc (0:G) 1):=by
      intro Q hQ t _
      refine ⟨hQ.1 t,?_⟩
      calc Q t<= ∑ s,Q s:=Finset.single_le_sum (fun s _=>hQ.1 s) (_mu t)
      _ = 1:=hQ.2.1
    have hΔ_compact:IsCompact Δ:= (isCompact_univ_pi (fun _=>isCompact_Icc)).of_isClosed_subset hΔ_closed hΔ_bdd;have e9:R ∈ Δ:=⟨hR.1,hR.2,hRs⟩;obtain ⟨P,v1,g2⟩:= hΔ_compact.exists_isMaxOn ⟨R,e9⟩ (qbc KY KZ a).continuousOn;have b:qf P:=⟨v1.1,v1.2.1⟩;have j:∀ u v x,x ∉ S->P (u,v,x)=0:=v1.2.2;have h8:qo KY KZ a R<=qo KY KZ a P:=g2 e9
    by_cases hzeroU:∃ u₀:Fin kU,∀ v x,P (u₀,v,x)=0
    · obtain ⟨u₀,hu₀⟩:=hzeroU;obtain ⟨kU1,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:kU≠0)
      obtain ⟨v2,_,g8⟩:=x5 KY KZ a b u₀ hu₀;obtain ⟨kU',kV',R',h1,h2,h3,h4,h5,h6⟩:= ih kU1 kV (by omega) _ v2 (fun u v x hx=>j _ v x hx)
      exact ⟨kU',kV',R',h1,h2,h3,h4,h5,_lt h8 (by rw [← g8];exact h6)⟩
    · by_cases hzeroV:∃ v₀:Fin kV,∀ u x,P (u,v₀,x)=0
      · obtain ⟨v₀,hv₀⟩:=hzeroV;obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:kV≠0)
        let Ps:Fin (r+1)×Fin kU×X->G:=fun t=>P (t.2.1,t.1,t.2.2)
        have g6:qf Ps:=by
          refine ⟨fun t=>b.1 _,?_⟩
          let e:(Fin (r+1)×Fin kU×X) ≃ (Fin kU×Fin (r+1)×X):=
            { toFun:=fun t=>(t.2.1,t.1,t.2.2)
              invFun:=fun t=>(t.2.1,t.1,t.2.2)
              left_inv:=fun _=>rfl
              right_inv:=fun _=>rfl }
          exact (_fse e Ps P (fun _=>rfl)).trans b.2
        obtain ⟨u0,_,e7⟩:=x5 KZ KY a g6 v₀ (fun u x=>hv₀ u x)
        let P':Fin kU×Fin r×X->G:=fun t=>P (t.1,v₀.succAbove t.2.1,t.2.2)
        have g7:qf P':=by
          refine ⟨fun t=>b.1 _,?_⟩
          let e:(Fin kU×Fin r×X) ≃ (Fin r×Fin kU×X):=
            { toFun:=fun t=>(t.2.1,t.1,t.2.2)
              invFun:=fun t=>(t.2.1,t.1,t.2.2)
              left_inv:=fun _=>rfl
              right_inv:=fun _=>rfl }
          exact (_fse e P' _ (fun _=>rfl)).trans u0.2
        have g8:qo KY KZ a P'=qo KY KZ a P:=by
          calc
            (qo KY KZ a P') = qo KZ KY a (fun t:Fin r×Fin kU×X=>P' (t.2.1,t.1,t.2.2)):= (xq KY KZ a P').symm
            _ = qo KZ KY a Ps:=e7
            _ = qo KY KZ a P:=xq KY KZ a P
        obtain ⟨kU',kV',R',h1,h2,h3,h4,h5,h6⟩:= ih kU r (by omega) P' g7 (fun u v x hx=>j u _ x hx)
        exact ⟨kU',kV',R',h1,h2,h3,h4,h5,_lt h8 (by rw [← g8];exact h6)⟩
      ·
        push Not at hzeroU hzeroV
        have h9:∀ u:Fin kU,0 < ∑ v:Fin kV,∑ x:X,P (u,v,x):=by
          intro u;obtain ⟨v,x,g5⟩:=hzeroU u;have b3:0<P (u,v,x):=_lln (b.1 _) (Ne.symm g5)
          calc 0<P (u,v,x):=b3
          _<= ∑ x':X,P (u,v,x'):=Finset.single_le_sum (f:=fun x'=>P (u,v,x')) (fun _ _=>b.1 _) (_mu x)
          _<= ∑ v':Fin kV,∑ x':X,P (u,v',x'):= Finset.single_le_sum (f:=fun v'=> ∑ x':X,P (u,v',x')) (fun _ _=>_sn (fun _ _=>b.1 _)) (_mu v)
        have g0:∀ v:Fin kV,0 < ∑ u:Fin kU,∑ x:X,P (u,v,x):=by
          intro v;obtain ⟨u,x,g5⟩:=hzeroV v;have b3:0<P (u,v,x):=_lln (b.1 _) (Ne.symm g5)
          calc 0<P (u,v,x):=b3
          _<= ∑ x':X,P (u,v,x'):=Finset.single_le_sum (f:=fun x'=>P (u,v,x')) (fun _ _=>b.1 _) (_mu x)
          _<= ∑ u':Fin kU,∑ x':X,P (u',v,x'):= Finset.single_le_sum (f:=fun u'=> ∑ x':X,P (u',v,x')) (fun _ _=>_sn (fun _ _=>b.1 _)) (_mu u)
        have d1:S.Nonempty:=by
          by_contra hemp;rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have:∑ t:Fin kU×Fin kV×X,P t=0:= _sz (fun ⟨u,v,x⟩ _=>j u v x (by simp [hemp]))
          linarith [b.2]
        obtain ⟨e8,v3⟩:=d1
        let S':Finset X:=S.erase e8
        have a3:S'.card=S.card-1:=Finset.card_erase_of_mem v3
        let L:((Fin kU->G)×(Fin kV->G)) →ₗ[G] (G×G×({x // x ∈ S'} -> G)):=
          { toFun:=fun φ=>
              (∑ u:Fin kU,(∑ v:Fin kV,∑ x:X,P (u,v,x)) * φ.1 u,∑ v:Fin kV,(∑ u:Fin kU,∑ x:X,P (u,v,x)) * φ.2 v,fun x=>
                 (∑ u:Fin kU,(∑ v:Fin kV,P (u,v,x.1)) * φ.1 u) -
                 (∑ v:Fin kV,(∑ u:Fin kU,P (u,v,x.1)) * φ.2 v))
            map_add':=fun φ ψ=> by
              refine Prod.ext ?_ (Prod.ext ?_ (funext fun x=>?_))
              · simp only [Prod.fst_add,Pi.add_apply,mul_add,_sa]
              · simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,mul_add,_sa]
              · simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,mul_add,_sa];ring
            map_smul':=fun c φ=> by
              refine Prod.ext ?_ (Prod.ext ?_ (funext fun x=>?_))
              · simp only [Prod.smul_fst,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,_ms]
                refine _sr (fun u _=> by ring)
              · simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,_ms]
                refine _sr (fun v _=> by ring)
              · simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sub,_ms];congr 1 <;> refine _sr (fun _ _=> by ring) }
        have h20:Module.finrank G (G×G×({x // x ∈ S'} -> G)) < Module.finrank G ((Fin kU->G)×(Fin kV->G)):=by
          simp only [Module.finrank_prod,Module.finrank_self,Module.finrank_pi,_cf,Fintype.card_coe,a3];have:1<=S.card:=Finset.one_le_card.mpr ⟨e8,v3⟩;omega
        have u1:∃ φ:(Fin kU->G)×(Fin kV->G),φ ≠ 0/\L φ=0:=by
          by_contra htriv;push Not at htriv
          have h21:Function.Injective L:= (LinearMap.ker_eq_bot).mp ((Submodule.eq_bot_iff _).mpr (fun φ hφ=> by
              by_contra g5;exact htriv φ g5 hφ))
          have h31:=LinearMap.finrank_le_finrank_of_injective h21;omega
        obtain ⟨⟨φU,φV⟩,hφ_ne,hL0⟩:=u1;have c2:∑ u:Fin kU,(∑ v:Fin kV,∑ x:X,P (u,v,x)) * φU u=0:= congrArg Prod.fst hL0;have c3:∑ v:Fin kV,(∑ u:Fin kU,∑ x:X,P (u,v,x)) * φV v=0:= congrArg (fun z=>z.2.1) hL0
        have a0:∀ x ∈ S',(∑ u:Fin kU,(∑ v:Fin kV,P (u,v,x)) * φU u) = ∑ v:Fin kV,(∑ u:Fin kU,P (u,v,x)) * φV v:=by
          intro x hx;have:=congrFun (congrArg (fun z=>z.2.2) hL0) ⟨x,hx⟩;dsimp [L] at this;linarith
        have hEX:∀ x:X,(∑ u:Fin kU,(∑ v:Fin kV,P (u,v,x)) * φU u) = ∑ v:Fin kV,(∑ u:Fin kU,P (u,v,x)) * φV v:=by
          intro x
          by_cases hxS:x ∈ S
          · by_cases hxr:x=e8
            · subst hxr
              have d2:∑ y ∈ S,∑ u:Fin kU,(∑ v:Fin kV,P (u,v,y)) * φU u=0:=by
                rw [_cm]
                trans ∑ u:Fin kU,(∑ v:Fin kV,∑ y:X,P (u,v,y)) * φU u
                · refine _sr (fun u _=>?_)
                  rw [← _sm];congr 1;rw [_cm]
                  refine _sr (fun v _=>?_)
                  exact Finset.sum_subset (Finset.subset_univ S) (fun y _ hy=>j u v y hy)
                · exact c2
              have d3:∑ y ∈ S,∑ v:Fin kV,(∑ u:Fin kU,P (u,v,y)) * φV v=0:=by
                rw [_cm]
                trans ∑ v:Fin kV,(∑ u:Fin kU,∑ y:X,P (u,v,y)) * φV v
                · refine _sr (fun v _=>?_)
                  rw [← _sm];congr 1;rw [_cm]
                  refine _sr (fun u _=>?_)
                  exact Finset.sum_subset (Finset.subset_univ S) (fun y _ hy=>j u v y hy)
                · exact c3
              rw [← Finset.add_sum_erase _ _ v3] at d2 d3;have h26:∑ y ∈ S',∑ u:Fin kU,(∑ v:Fin kV,P (u,v,y)) * φU u = ∑ y ∈ S',∑ v:Fin kV,(∑ u:Fin kU,P (u,v,y)) * φV v:= _sr (fun y hy=>a0 y hy);linarith
            · exact a0 x (Finset.mem_erase.mpr ⟨hxr,hxS⟩)
          · simp [j _ _ x hxS]
        have u2:(∃ u,0 < φU u)\/(∃ v,0 < φV v):=by
          by_contra hno;push Not at hno
          have d4:∀ u,φU u=0:=fun u=> by
            by_contra g5
            have d5:φU u<0:=_lln (hno.1 u) g5
            have a4:∑ u':Fin kU,(∑ v:Fin kV,∑ x:X,P (u',v,x)) * φU u' < 0:=by
              have:=Finset.sum_lt_sum (s:=Finset.univ) (f:=fun u'=>(∑ v,∑ x,P (u',v,x)) * φU u') (g:=fun _=>0) (fun u' _=>mul_nonpos_of_nonneg_of_nonpos (_lo (h9 u')) (hno.1 u')) ⟨u,_mu u,mul_neg_of_pos_of_neg (h9 u) d5⟩
              simpa using this
            linarith [c2]
          have d6:∀ v,φV v=0:=fun v=> by
            by_contra g5
            have d5:φV v<0:=_lln (hno.2 v) g5
            have a4:∑ v':Fin kV,(∑ u:Fin kU,∑ x:X,P (u,v',x)) * φV v' < 0:=by
              have:=Finset.sum_lt_sum (s:=Finset.univ) (f:=fun v'=>(∑ u,∑ x,P (u,v',x)) * φV v') (g:=fun _=>0) (fun v' _=>mul_nonpos_of_nonneg_of_nonpos (_lo (g0 v')) (hno.2 v')) ⟨v,_mu v,mul_neg_of_pos_of_neg (g0 v) d5⟩
              simpa using this
            linarith [c3]
          exact hφ_ne (Prod.ext (funext d4) (funext d6))
        have b4:(∃ u,φU u<0)\/(∃ v,φV v<0):=by
          by_contra hno;push Not at hno
          have d4:∀ u,φU u=0:=fun u=> by
            by_contra g5
            have d7:0 < φU u:=_lln (hno.1 u) (Ne.symm g5)
            have a5:0 < ∑ u':Fin kU,(∑ v:Fin kV,∑ x:X,P (u',v,x)) * φU u':=by
              have:=Finset.sum_lt_sum (s:=Finset.univ) (f:=fun _=>0) (g:=fun u'=>(∑ v,∑ x,P (u',v,x)) * φU u') (fun u' _=>_mn (_lo (h9 u')) (hno.1 u')) ⟨u,_mu u,mul_pos (h9 u) d7⟩
              simpa using this
            linarith [c2]
          have d6:∀ v,φV v=0:=fun v=> by
            by_contra g5
            have d7:0 < φV v:=_lln (hno.2 v) (Ne.symm g5)
            have a5:0 < ∑ v':Fin kV,(∑ u:Fin kU,∑ x:X,P (u,v',x)) * φV v':=by
              have:=Finset.sum_lt_sum (s:=Finset.univ) (f:=fun _=>0) (g:=fun v'=>(∑ u,∑ x,P (u,v',x)) * φV v') (fun v' _=>_mn (_lo (g0 v')) (hno.2 v')) ⟨v,_mu v,mul_pos (g0 v) d7⟩
              simpa using this
            linarith [c3]
          exact hφ_ne (Prod.ext (funext d4) (funext d6))
        let e1:Finset G:=
          (Finset.univ.image φU) ∪ (Finset.univ.image φV)
        have u3:e1.Nonempty:=by
          rcases u2 with ⟨u,_⟩ | ⟨v,_⟩
          · exact ⟨φU u,Finset.mem_union_left _ (Finset.mem_image_of_mem _ (_mu u))⟩
          · exact ⟨φV v,Finset.mem_union_right _ (Finset.mem_image_of_mem _ (_mu v))⟩
        let g9:=e1.max' u3
        let h0:=(e1.image Neg.neg).max' (u3.image _)
        have a1:0<g9:=by
          rcases u2 with ⟨u,hu⟩ | ⟨v,hv⟩
          · exact _lll hu (Finset.le_max' _ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (_mu u))))
          · exact _lll hv (Finset.le_max' _ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (_mu v))))
        have u8:0<h0:=by
          rcases b4 with ⟨u,hu⟩ | ⟨v,hv⟩
          · exact _lll (neg_pos.mpr hu) (Finset.le_max' _ _
              (Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (_mu u)))))
          · exact _lll (neg_pos.mpr hv) (Finset.le_max' _ _
              (Finset.mem_image_of_mem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (_mu v)))))
        let ε₁:G:=-(1/g9)
        let ε₂:G:=1/h0
        have hε₁_neg:ε₁ < 0:=neg_lt_zero.mpr (_dp one_pos a1);have hε₂_pos:0 < ε₂:=_dp one_pos u8
        have u9:∀ ε,ε₁ <= ε -> ε <= ε₂ -> (∀ u,0<=1 + ε * φU u)/\(∀ v,0<=1 + ε * φV v):=by
          intro ε hlo hhi
          have a2:∀ x ∈ e1,0<=1 + ε * x:=by
            intro x hx;have d8:x<=g9:=Finset.le_max' _ x hx;have c4:-x<=h0:=Finset.le_max' _ (-x) (Finset.mem_image_of_mem _ hx)
            by_cases hxp:0<=x
            · have:ε₁ * x<=ε * x:=_mr hlo hxp
              have h1:-1<=ε₁ * x:=by
                have h22:x/g9<=1:=(div_le_one a1).mpr d8;have heq:ε₁ * x=-(x/g9):=(by dsimp [ε₁];ring);linarith
              linarith
            · push Not at hxp
              have:ε₂ * x<=ε * x:=mul_le_mul_of_nonpos_right hhi (_lo hxp)
              have h1:-1<=ε₂ * x:=by
                have h22:(-x)/h0<=1:=(div_le_one u8).mpr c4;have heq:ε₂ * x=-((-x)/h0):=(by dsimp [ε₂];ring);linarith
              linarith
          exact ⟨fun u=>a2 (φU u) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (_mu u))),fun v=>a2 (φV v) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (_mu v)))⟩
        let P₁ (ε:G):Fin kU×Fin kV×X->G:=fun t=>P t*(1 + ε * φU t.1)
        let P₂ (ε:G):Fin kU×Fin kV×X->G:=fun t=>P t*(1 + ε * φV t.2.1)
        have k:∀ ε,ε₁ <= ε -> ε <= ε₂ -> P₁ ε ∈ Δ:=by
          intro ε hlo hhi
          refine ⟨fun t=>_mn (b.1 t) ((u9 ε hlo hhi).1 t.1),?_,?_⟩
          · dsimp [P₁];rw [_sp]
            trans ∑ u:Fin kU,((∑ v:Fin kV,∑ x:X,P (u,v,x)) +ε * ((∑ v:Fin kV,∑ x:X,P (u,v,x)) * φU u))
            · refine _sr (fun u _=>?_)
              rw [_sp];simp_rw [← _sm];ring
            · rw [_sa,← _ms,c2,mul_zero,_az];have:=b.2;rw [_sp] at this;simp_rw [_sp] at this;exact this
          · intro u v x hx;dsimp [P₁];rw [j u v x hx,zero_mul]
        have q:∀ ε,ε₁ <= ε -> ε <= ε₂ -> P₂ ε ∈ Δ:=by
          intro ε hlo hhi
          refine ⟨fun t=>_mn (b.1 t) ((u9 ε hlo hhi).2 t.2.1),?_,?_⟩
          · dsimp [P₂];rw [_sp];simp_rw [_sp];rw [_cm]
            trans ∑ v:Fin kV,((∑ u:Fin kU,∑ x:X,P (u,v,x)) +ε * ((∑ u:Fin kU,∑ x:X,P (u,v,x)) * φV v))
            · refine _sr (fun v _=>?_)
              simp_rw [← _sm];ring
            · rw [_sa,← _ms,c3,mul_zero,_az];have:=b.2;rw [_sp] at this;simp_rw [_sp] at this;rw [_cm];exact this
          · intro u v x hx;dsimp [P₂];rw [j u v x hx,zero_mul]
        let t:G:=(-ε₁)/(ε₂ - ε₁)
        have b5:0 < ε₂ - ε₁:=(by linarith);have ht0:0<t:=_dp (neg_pos.mpr hε₁_neg) b5
        have ht1:t<1:=(div_lt_one b5).mpr (by linarith)
        have k0:(1-t) * ε₁ + t * ε₂=0:=by
          dsimp [t];field_simp [_ng b5];ring
        have g3:∀ ε,push (fun s:Fin kU×Fin kV×X=>s.2.2) (P₁ ε) = push (fun s:Fin kU×Fin kV×X=>s.2.2) (P₂ ε):=by
          intro ε;funext x;simp only [push,P₁,P₂,_sp]
          have h1:(∑ u:Fin kU,∑ v:Fin kV,∑ x':X,if x'=x then P (u,v,x')*(1 + ε * φU u) else 0) = (∑ u:Fin kU,∑ v:Fin kV,P (u,v,x)) +ε * ∑ u:Fin kU,(∑ v:Fin kV,P (u,v,x)) * φU u:=by
            trans ∑ u:Fin kU,∑ v:Fin kV,P (u,v,x)*(1 + ε * φU u)
            · refine _sr (fun u _=>_sr (fun v _=> by simp))
            · simp_rw [← _sm,mul_add,_mo,_sa,_ms];congr 1;refine _sr (fun u _=> by ring)
          have h2:(∑ u:Fin kU,∑ v:Fin kV,∑ x':X,if x'=x then P (u,v,x')*(1 + ε * φV v) else 0) = (∑ u:Fin kU,∑ v:Fin kV,P (u,v,x)) +ε * ∑ v:Fin kV,(∑ u:Fin kU,P (u,v,x)) * φV v:=by
            trans ∑ u:Fin kU,∑ v:Fin kV,P (u,v,x)*(1 + ε * φV v)
            · refine _sr (fun u _=>_sr (fun v _=> by simp))
            · rw [_cm];simp_rw [← _sm,mul_add,_mo,_sa,_ms];congr 1
              · rw [_cm]
              · refine _sr (fun v _=> by ring)
          rw [h1,h2,hEX x]
        have e2 : (1/2:G)*qo KY KZ a (P₁ 0)+(1/2:G)*qo KY KZ a (P₂ 0)<= (1-t)*((1/2:G)*qo KY KZ a (P₁ ε₁)+(1/2:G)*qo KY KZ a (P₂ ε₁)) +t*((1/2:G)*qo KY KZ a (P₁ ε₂)+(1/2:G)*qo KY KZ a (P₂ ε₂)):=by
          have u4:P₁ 0=fun s=>(1-t)*P₁ ε₁ s+t*P₁ ε₂ s:=by
            funext s;dsimp [P₁]
            calc P s*(1+0 * φU s.1)=P s*(1+((1-t) * ε₁ + t * ε₂) * φU s.1):=by rw [k0]
              _ = (1-t)*(P s*(1 + ε₁ * φU s.1))+t*(P s*(1 + ε₂ * φU s.1)):=by ring
          have a6:P₂ 0=fun s=>(1-t)*P₂ ε₁ s+t*P₂ ε₂ s:=by
            funext s;dsimp [P₂]
            calc P s*(1+0 * φV s.2.1)=P s*(1+((1-t) * ε₁ + t * ε₂) * φV s.2.1):=by rw [k0]
              _ = (1-t)*(P s*(1 + ε₁ * φV s.2.1))+t*(P s*(1 + ε₂ * φV s.2.1)):=by ring
          have b6:∀ (vz:Fin kV×Z),qc KZ (push (fun s:Fin kU×Fin kV×X=>(s.2.1,s.2.2)) (P₁ 0)) vz = (1-t)*qc KZ (push (fun s=>(s.2.1,s.2.2)) (P₁ ε₁)) vz +t*qc KZ (push (fun s=>(s.2.1,s.2.2)) (P₁ ε₂)) vz:=by
            intro vz;rw [u4];dsimp [qc];rw [_ms,_ms,← _sa]
            refine _sr (fun x _=>?_)
            rw [z4];ring
          have b7:∀ (uy:Fin kU×Y),qc KY (push (fun s:Fin kU×Fin kV×X=>(s.1,s.2.2)) (P₂ 0)) uy = (1-t)*qc KY (push (fun s=>(s.1,s.2.2)) (P₂ ε₁)) uy +t*qc KY (push (fun s=>(s.1,s.2.2)) (P₂ ε₂)) uy:=by
            intro uy;rw [a6];dsimp [qc];rw [_ms,_ms,← _sa]
            refine _sr (fun x _=>?_)
            rw [z4];ring
          have k1:∀ Q:Fin kU×Fin kV×X->G,push Prod.snd (qc KZ (push (fun s=>(s.2.1,s.2.2)) Q)) = qb KZ (push (fun s=>s.2.2) Q):= fun Q=>zm KZ Q (fun s=>(s.2.1,s.2.2));have k2:∀ Q:Fin kU×Fin kV×X->G,push Prod.snd (qc KY (push (fun s=>(s.1,s.2.2)) Q)) = qb KY (push (fun s=>s.2.2) Q):= fun Q=>zm KY Q (fun s=>(s.1,s.2.2));have k3:=we (zc u7 (fun s:Fin kU×Fin kV×X=>(s.2.1,s.2.2)) (k ε₁ le_rfl (_lo (lt_trans hε₁_neg hε₂_pos))).1) (zc u7 (fun s:Fin kU×Fin kV×X=>(s.2.1,s.2.2)) (k ε₂ (_lo (lt_trans hε₁_neg hε₂_pos)) le_rfl).1) (_lo ht0) (_lo ht1);have g1:=we (zc u6 (fun s:Fin kU×Fin kV×X=>(s.1,s.2.2)) (q ε₁ le_rfl (_lo (lt_trans hε₁_neg hε₂_pos))).1) (zc u6 (fun s:Fin kU×Fin kV×X=>(s.1,s.2.2)) (q ε₂ (_lo (lt_trans hε₁_neg hε₂_pos)) le_rfl).1) (_lo ht0) (_lo ht1);dsimp only at k3 g1;rw [← funext b6,k1,k1,k1] at k3;rw [← funext b7,k2,k2,k2] at g1;have e3:∀ ε,ε₁ <= ε -> ε <= ε₂ -> o (push (fun s=>(s.1,s.2.1)) (P₁ ε)) -o (qc KY (push (fun s=>(s.1,s.2.2)) (P₁ ε))) = ∑ u:Fin kU,(1 + ε * φU u) *(∑ v:Fin kV,negMulLog (push (fun s=>(s.1,s.2.1)) P (u,v)) -∑ y:Y,negMulLog (qc KY (push (fun s=>(s.1,s.2.2)) P) (u,y))):= fun ε hlo hhi=>jo KY u6 a8 b.1 φU (u9 ε hlo hhi).1
          have e4:∀ ε,ε₁ <= ε -> ε <= ε₂ -> o (push (fun s=>(s.1,s.2.1)) (P₂ ε)) -o (qc KZ (push (fun s=>(s.2.1,s.2.2)) (P₂ ε))) = ∑ v:Fin kV,(1 + ε * φV v) *(∑ u:Fin kU,negMulLog (push (fun s=>(s.1,s.2.1)) P (u,v)) -∑ z:Z,negMulLog (qc KZ (push (fun s=>(s.2.1,s.2.2)) P) (v,z))):=by
            intro ε hlo hhi
            let Ps:Fin kV×Fin kU×X->G:=fun s=>P (s.2.1,s.1,s.2.2)
            have h:=jo KZ u7 a9 (P:=Ps) (fun _=>b.1 _) φV (u9 ε hlo hhi).2
            let eUV:(Fin kU×Fin kV) ≃ (Fin kV×Fin kU):=_epc _ _
            let eS:(Fin kU×Fin kV×X) ≃ (Fin kV×Fin kU×X):=
              { toFun:=fun s=>(s.2.1,s.1,s.2.2)
                invFun:=fun s=>(s.2.1,s.1,s.2.2)
                left_inv:=fun _=>rfl
                right_inv:=fun _=>rfl }
            have h1:o (push (fun s=>(s.1,s.2.1)) (P₂ ε)) = o (push (fun s:Fin kV×Fin kU×X=>(s.1,s.2.1)) (fun s=>Ps s*(1 + ε * φV s.1))):=by
              have:push (fun s:Fin kV×Fin kU×X=>(s.1,s.2.1)) (fun s=>Ps s*(1 + ε * φV s.1)) = push eUV (push (fun s=>(s.1,s.2.1)) (P₂ ε)):=by
                funext vu;rw [T];simp only [push,Ps,P₂,eUV];exact _fse eS.symm _ _ (fun ⟨_,_,_⟩=> by simp [eS];split_ifs with h <;> simp [h])
              rw [this,qa]
            have h2:qc KZ (push (fun s=>(s.2.1,s.2.2)) (P₂ ε)) = qc KZ (push (fun s:Fin kV×Fin kU×X=>(s.1,s.2.2)) (fun s=>Ps s*(1 + ε * φV s.1))):=by
              funext vz;simp only [qc];refine _sr (fun x _=>?_)
              congr 1;simp only [push,Ps,P₂];exact _fse eS _ _ (fun ⟨_,_,_⟩=> by simp [eS])
            have h3:∀ v u,push (fun s:Fin kV×Fin kU×X=>(s.1,s.2.1)) Ps (v,u) = push (fun s=>(s.1,s.2.1)) P (u,v):=by
              intro v u;simp only [push,Ps];exact _fse eS.symm _ _ (fun ⟨_,_,_⟩=> by simp [eS,and_comm])
            have h4:∀ v z,qc KZ (push (fun s:Fin kV×Fin kU×X=>(s.1,s.2.2)) Ps) (v,z) = qc KZ (push (fun s=>(s.2.1,s.2.2)) P) (v,z):=by
              intro v z;simp only [qc];refine _sr (fun x _=>?_)
              congr 1;simp only [push,Ps];exact _fse eS.symm _ _ (fun ⟨_,_,_⟩=> by simp [eS])
            rw [h1,h2,h]
            refine _sr (fun v _=>?_)
            simp_rw [h3,h4]
          have u5:∀ {ι:Type} [FT ι] (f g:ι -> G),(∑ i,(1+0*f i)*g i) = (1-t)*(∑ i,(1 + ε₁ * f i)*g i)+t*(∑ i,(1 + ε₂ * f i)*g i):=by
            intro ι _ f g;rw [_ms,_ms,← _sa]
            refine _sr (fun i _=>?_)
            calc (1+0*f i)*g i=(1+((1-t) * ε₁ + t * ε₂)*f i)*g i:=by rw [k0]
            _ = (1-t)*((1 + ε₁ * f i)*g i)+t*((1 + ε₂ * f i)*g i):=by ring
          have c5 : (∑ x:X,push (fun s=>s.2.2) (P₁ 0) x*a x) = (1-t)*(∑ x:X,push (fun s=>s.2.2) (P₁ ε₁) x*a x) +t*(∑ x:X,push (fun s=>s.2.2) (P₁ ε₂) x*a x):=by
            rw [u4,_ms,_ms,← _sa]
            refine _sr (fun x _=>?_)
            rw [z4];ring
          have v0:ε₁ <= 0/\0<=ε₂:=⟨_lo hε₁_neg,_lo hε₂_pos⟩;have h7:ε₁ <= ε₂:=_lo (lt_trans hε₁_neg hε₂_pos);dsimp [qo];rw [← g3 0,← g3 ε₁,← g3 ε₂];have d9:=e3 0 v0.1 v0.2;have h10:=e3 ε₁ le_rfl h7;have h11:=e3 ε₂ h7 le_rfl;have h13:=e4 0 v0.1 v0.2;have h14:=e4 ε₁ le_rfl h7;have h15:=e4 ε₂ h7 le_rfl
          have b8:=u5 φU (fun u=>
            ∑ v:Fin kV,negMulLog (push (fun s=>(s.1,s.2.1)) P (u,v)) -
            ∑ y:Y,negMulLog (qc KY (push (fun s=>(s.1,s.2.2)) P) (u,y)))
          have b9:=u5 φV (fun v=>
            ∑ u:Fin kU,negMulLog (push (fun s=>(s.1,s.2.1)) P (u,v)) -
            ∑ z:Z,negMulLog (qc KZ (push (fun s=>(s.2.1,s.2.2)) P) (v,z)))
          rw [← g3 0,← g3 ε₁,← g3 ε₂] at g1
          have c6:(o (push (fun s=>(s.1,s.2.1)) (P₁ 0))-o (qc KY (push (fun s=>(s.1,s.2.2)) (P₁ 0)))) = (1-t)*(o (push (fun s=>(s.1,s.2.1)) (P₁ ε₁))-o (qc KY (push (fun s=>(s.1,s.2.2)) (P₁ ε₁)))) +t*(o (push (fun s=>(s.1,s.2.1)) (P₁ ε₂))-o (qc KY (push (fun s=>(s.1,s.2.2)) (P₁ ε₂)))):=by
            rw [d9,h10,h11];exact b8
          have c7:(o (push (fun s=>(s.1,s.2.1)) (P₂ 0))-o (qc KZ (push (fun s=>(s.2.1,s.2.2)) (P₂ 0)))) = (1-t)*(o (push (fun s=>(s.1,s.2.1)) (P₂ ε₁))-o (qc KZ (push (fun s=>(s.2.1,s.2.2)) (P₂ ε₁)))) +t*(o (push (fun s=>(s.1,s.2.1)) (P₂ ε₂))-o (qc KZ (push (fun s=>(s.2.1,s.2.2)) (P₂ ε₂)))):=by
            rw [h13,h14,h15];exact b9
          have h23 : ((1-t)*((1/2:G)*(1/2*o (qb KY (push (fun t=>t.2.2) (P₁ ε₁))) +1/2*o (qb KZ (push (fun t=>t.2.2) (P₁ ε₁))) +o (push (fun t=>(t.1,t.2.1)) (P₁ ε₁)) -o (qc KY (push (fun t=>(t.1,t.2.2)) (P₁ ε₁))) -o (qc KZ (push (fun t=>(t.2.1,t.2.2)) (P₁ ε₁))) +∑ x,push (fun t=>t.2.2) (P₁ ε₁) x*a x) +(1/2:G)*(1/2*o (qb KY (push (fun t=>t.2.2) (P₁ ε₁))) +1/2*o (qb KZ (push (fun t=>t.2.2) (P₁ ε₁))) +o (push (fun t=>(t.1,t.2.1)) (P₂ ε₁)) -o (qc KY (push (fun t=>(t.1,t.2.2)) (P₂ ε₁))) -o (qc KZ (push (fun t=>(t.2.1,t.2.2)) (P₂ ε₁))) +∑ x,push (fun t=>t.2.2) (P₁ ε₁) x*a x)) +t*((1/2:G)*(1/2*o (qb KY (push (fun t=>t.2.2) (P₁ ε₂))) +1/2*o (qb KZ (push (fun t=>t.2.2) (P₁ ε₂))) +o (push (fun t=>(t.1,t.2.1)) (P₁ ε₂)) -o (qc KY (push (fun t=>(t.1,t.2.2)) (P₁ ε₂))) -o (qc KZ (push (fun t=>(t.2.1,t.2.2)) (P₁ ε₂))) +∑ x,push (fun t=>t.2.2) (P₁ ε₂) x*a x) +(1/2:G)*(1/2*o (qb KY (push (fun t=>t.2.2) (P₁ ε₂))) +1/2*o (qb KZ (push (fun t=>t.2.2) (P₁ ε₂))) +o (push (fun t=>(t.1,t.2.1)) (P₂ ε₂)) -o (qc KY (push (fun t=>(t.1,t.2.2)) (P₂ ε₂))) -o (qc KZ (push (fun t=>(t.2.1,t.2.2)) (P₂ ε₂))) +∑ x,push (fun t=>t.2.2) (P₁ ε₂) x*a x))) -((1/2:G)*(1/2*o (qb KY (push (fun t=>t.2.2) (P₁ 0))) +1/2*o (qb KZ (push (fun t=>t.2.2) (P₁ 0))) +o (push (fun t=>(t.1,t.2.1)) (P₁ 0)) -o (qc KY (push (fun t=>(t.1,t.2.2)) (P₁ 0))) -o (qc KZ (push (fun t=>(t.2.1,t.2.2)) (P₁ 0))) +∑ x,push (fun t=>t.2.2) (P₁ 0) x*a x) +(1/2:G)*(1/2*o (qb KY (push (fun t=>t.2.2) (P₁ 0))) +1/2*o (qb KZ (push (fun t=>t.2.2) (P₁ 0))) +o (push (fun t=>(t.1,t.2.1)) (P₂ 0)) -o (qc KY (push (fun t=>(t.1,t.2.2)) (P₂ 0))) -o (qc KZ (push (fun t=>(t.2.1,t.2.2)) (P₂ 0))) +∑ x,push (fun t=>t.2.2) (P₁ 0) x*a x)) = (1/2:G)*(((1-t)*(o (qb KY (push (fun t=>t.2.2) (P₁ ε₁))) -o (qc KY (push (fun t=>(t.1,t.2.2)) (P₂ ε₁)))) +t*(o (qb KY (push (fun t=>t.2.2) (P₁ ε₂))) -o (qc KY (push (fun t=>(t.1,t.2.2)) (P₂ ε₂))))) -(o (qb KY (push (fun t=>t.2.2) (P₁ 0))) -o (qc KY (push (fun t=>(t.1,t.2.2)) (P₂ 0))))) +
              (1/2:G)*(((1-t)*(o (qb KZ (push (fun t=>t.2.2) (P₁ ε₁))) -o (qc KZ (push (fun t=>(t.2.1,t.2.2)) (P₁ ε₁)))) +t*(o (qb KZ (push (fun t=>t.2.2) (P₁ ε₂))) -o (qc KZ (push (fun t=>(t.2.1,t.2.2)) (P₁ ε₂))))) -(o (qb KZ (push (fun t=>t.2.2) (P₁ 0))) -o (qc KZ (push (fun t=>(t.2.1,t.2.2)) (P₁ 0))))) +
              (1/2:G)*(((1-t)*(o (push (fun t=>(t.1,t.2.1)) (P₁ ε₁)) -o (qc KY (push (fun t=>(t.1,t.2.2)) (P₁ ε₁)))) +t*(o (push (fun t=>(t.1,t.2.1)) (P₁ ε₂)) -o (qc KY (push (fun t=>(t.1,t.2.2)) (P₁ ε₂))))) -(o (push (fun t=>(t.1,t.2.1)) (P₁ 0)) -o (qc KY (push (fun t=>(t.1,t.2.2)) (P₁ 0))))) +
              (1/2:G)*(((1-t)*(o (push (fun t=>(t.1,t.2.1)) (P₂ ε₁)) -o (qc KZ (push (fun t=>(t.2.1,t.2.2)) (P₂ ε₁)))) +t*(o (push (fun t=>(t.1,t.2.1)) (P₂ ε₂)) -o (qc KZ (push (fun t=>(t.2.1,t.2.2)) (P₂ ε₂))))) -(o (push (fun t=>(t.1,t.2.1)) (P₂ 0)) -o (qc KZ (push (fun t=>(t.2.1,t.2.2)) (P₂ 0))))) +
              (((1-t)*(∑ x,push (fun t=>t.2.2) (P₁ ε₁) x*a x) +t*(∑ x,push (fun t=>t.2.2) (P₁ ε₂) x*a x)) -(∑ x,push (fun t=>t.2.2) (P₁ 0) x*a x)):=by ring
          linarith [h23,g1,k3,c6,c7,c5]
        have h24:P₁ 0=P:=(by funext s;simp [P₁]);have h25:P₂ 0=P:=(by funext s;simp [P₂]);rw [h24,h25] at e2
        have h7:ε₁ <= ε₂:=_lo (lt_trans hε₁_neg hε₂_pos);have h27:qo KY KZ a (P₁ ε₁)<=qo KY KZ a P:=g2 (k ε₁ le_rfl h7);have h28:qo KY KZ a (P₂ ε₁)<=qo KY KZ a P:=g2 (q ε₁ le_rfl h7);have h29:qo KY KZ a (P₁ ε₂)<=qo KY KZ a P:=g2 (k ε₂ h7 le_rfl);have h30:qo KY KZ a (P₂ ε₂)<=qo KY KZ a P:=g2 (q ε₂ h7 le_rfl);have h16:qo KY KZ a (P₁ ε₂)=qo KY KZ a P:=(by nlinarith);have h17:qo KY KZ a (P₂ ε₂)=qo KY KZ a P:=(by nlinarith);have c8:h0 ∈ e1.image Neg.neg:=Finset.max'_mem _ _
        obtain ⟨c1,e0,h18⟩:=Finset.mem_image.mp c8
        have c0:1 + ε₂ * c1=0:=by
          dsimp [ε₂];have:c1=-h0:=(by linarith);rw [this];field_simp [_ng u8];ring
        rcases Finset.mem_union.mp e0 with hxU | hxV
        · obtain ⟨u₀,_,c9⟩:=Finset.mem_image.mp hxU;obtain ⟨kU1,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:kU≠0)
          have a7:qf (P₁ ε₂):=⟨(k ε₂ h7 le_rfl).1,(k ε₂ h7 le_rfl).2.1⟩
          have e5:∀ v x,P₁ ε₂ (u₀,v,x)=0:=fun v x=> by
            dsimp [P₁];rw [c9,c0,mul_zero]
          obtain ⟨v2,_,g8⟩:=x5 KY KZ a a7 u₀ e5;obtain ⟨kU',kV',R',h1,h2,h3,h4,h5,h6⟩:= ih kU1 kV (by omega) _ v2 (fun u v x hx=>(k ε₂ h7 le_rfl).2.2 _ v x hx)
          exact ⟨kU',kV',R',h1,h2,h3,h4,h5,_lt h8 (by rw [← h16,← g8];exact h6)⟩
        · obtain ⟨v₀,_,d0⟩:=Finset.mem_image.mp hxV;obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:kV≠0)
          have g4:qf (P₂ ε₂):=⟨(q ε₂ h7 le_rfl).1,(q ε₂ h7 le_rfl).2.1⟩
          have e6:∀ u x,P₂ ε₂ (u,v₀,x)=0:=fun u x=> by
            dsimp [P₂];rw [d0,c0,mul_zero]
          let Ps:Fin (r+1)×Fin kU×X->G:=fun s=>P₂ ε₂ (s.2.1,s.1,s.2.2)
          have g6:qf Ps:=by
            refine ⟨fun s=>g4.1 _,?_⟩
            let e:(Fin (r+1)×Fin kU×X) ≃ (Fin kU×Fin (r+1)×X):=
              { toFun:=fun s=>(s.2.1,s.1,s.2.2)
                invFun:=fun s=>(s.2.1,s.1,s.2.2)
                left_inv:=fun _=>rfl
                right_inv:=fun _=>rfl }
            exact (_fse e Ps (P₂ ε₂) (fun _=>rfl)).trans g4.2
          obtain ⟨u0,_,e7⟩:=x5 KZ KY a g6 v₀ (fun u x=>e6 u x)
          let P':Fin kU×Fin r×X->G:=fun s=>P₂ ε₂ (s.1,v₀.succAbove s.2.1,s.2.2)
          have g7:qf P':=by
            refine ⟨fun s=>g4.1 _,?_⟩
            let e:(Fin kU×Fin r×X) ≃ (Fin r×Fin kU×X):=
              { toFun:=fun s=>(s.2.1,s.1,s.2.2)
                invFun:=fun s=>(s.2.1,s.1,s.2.2)
                left_inv:=fun _=>rfl
                right_inv:=fun _=>rfl }
            exact (_fse e P' _ (fun _=>rfl)).trans u0.2
          have g8:qo KY KZ a P'=qo KY KZ a (P₂ ε₂):=by
            calc
              (qo KY KZ a P') = qo KZ KY a (fun s:Fin r×Fin kU×X=>P' (s.2.1,s.1,s.2.2)):= (xq KY KZ a P').symm
              _ = qo KZ KY a Ps:=e7
              _ = qo KY KZ a (P₂ ε₂):=xq KY KZ a (P₂ ε₂)
          obtain ⟨kU',kV',R',h1,h2,h3,h4,h5,h6⟩:= ih kU r (by omega) P' g7 (fun u v x hx=>(q ε₂ h7 le_rfl).2.2 u _ x hx)
          exact ⟨kU',kV',R',h1,h2,h3,h4,h5,_lt h8 (by rw [← h17,← g8];exact h6)⟩
end
lemma zf {α γ:Type*} [FT α] [FT γ] {p:α×γ -> G} (hp:∀ x,0<=p x) :
   let pC:=push Prod.snd p
   o p=o pC + ∑ c:γ,pC c*o (fun a=>p (a,c)/pC c):=by
 intro pC
 rw [w9 hp]
 congr 1;refine _sr (fun c _=>?_)
 by_cases hc:pC c=0
 · dsimp only [pC] at hc ⊢;rw [hc];simp
 · rw [if_neg hc]
noncomputable def q8 {kQ kU kV:ℕ} {X Y Z:Type*} [FT X] [FT Y] [FT Z] (W:X->Y×Z->G) (P:Fin kQ×Fin kU×Fin kV×X->G):G:=
 let joint:(Fin kQ×Fin kU×Fin kV×X)×(Y×Z)->G:=
  fun z=>P z.1*W z.1.2.2.2 z.2
 (1/2:G)*(z9 (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) joint) +zl (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) joint)) +
 (1/2:G)*(zl (push (fun z=>(z.1.2.1,z.2.1,z.1.1)) joint) +z9 (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) joint)) -
 zl (push (fun t=>(t.2.1,t.2.2.1,t.1)) P)
theorem wc {kQ kU kV:ℕ} {X Y Z:Type*} [FT X] [FT Y] [FT Z] {W:X->Y×Z->G} (hW:IsBC W) (a:X->G) (B0:G) (e7:∀ R:Fin kU×Fin kV×X->G,qf R-> qo (fun x y=> ∑ z:Z,W x (y,z)) (fun x z=> ∑ y:Y,W x (y,z)) a R<=B0) {P:Fin kQ×Fin kU×Fin kV×X->G} (hP:qf P) :
  let KY:X->Y->G:=fun x y=> ∑ z:Z,W x (y,z)
  let KZ:X->Z->G:=fun x z=> ∑ y:Y,W x (y,z)
  let pX:X->G:=push (fun t:Fin kQ×Fin kU×Fin kV×X=>t.2.2.2) P
  q8 W P<= (1/2:G)*o (qb KY pX)+(1/2:G)*o (qb KZ pX) -(∑ x:X,pX x*a x)+B0:=by
 classical
 intro KY KZ pX
 let i:(Fin kQ×Fin kU×Fin kV×X)×(Y×Z)->G:=
  fun z=>P z.1*W z.1.2.2.2 z.2
 have r:∀ z,0<=i z:=fun z=>_mn (hP.1 z.1) (hW.1 z.1.2.2.2 z.2)
 have j:∀ {A:Type} [FT A] (f:Fin kQ×Fin kU×Fin kV×X->A),push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y×Z)=>f z.1) i=push f P:=by
  intro A _ f;funext b
  simp only [push,i,_sp]
  refine _sr (fun q _=>_sr (fun u _=>
    _sr (fun v _=>_sr (fun x _=>?_))))
  split_ifs with h
  · have h6:∑ y:Y,∑ z:Z,P (q,u,v,x)*W x (y,z)=P (q,u,v,x):=by
      simp_rw [← _ms]
      have e8:∑ y:Y,∑ z:Z,W x (y,z)=1:=by
        rw [← _sp];exact hW.2 x
      rw [e8,_mo]
    exact h6
  · simp
 have u7:push Prod.fst (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y×Z)=>((z.1.1,z.1.2.1),z.2.1)) i) = push (fun t:Fin kQ×Fin kU×Fin kV×X=>(t.1,t.2.1)) P:=by
  rw [T];exact j (fun t=>(t.1,t.2.1))
 have u8:push Prod.fst (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y×Z)=>((z.1.1,z.1.2.2.1),z.2.2)) i) = push (fun t:Fin kQ×Fin kU×Fin kV×X=>(t.1,t.2.2.1)) P:=by
  rw [T];exact j (fun t=>(t.1,t.2.2.1))
 have u9:o (push (fun t:Fin kU×Y×Fin kQ=>(t.1,t.2.2)) (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y×Z)=>(z.1.2.1,z.2.1,z.1.1)) i)) = o (push (fun t:Fin kQ×Fin kU×Fin kV×X=>(t.1,t.2.1)) P):=by
  rw [T]
  have h:=j (fun t:Fin kQ×Fin kU×Fin kV×X=>(t.2.1,t.1))
  change o (push (fun z=>(z.1.2.1,z.1.1)) i)=_
  rw [h]
  have:push (fun t:Fin kQ×Fin kU×Fin kV×X=>(t.2.1,t.1)) P = push (_epc (Fin kQ) (Fin kU)) (push (fun t=>(t.1,t.2.1)) P):=by
    rw [T];rfl
  rw [this,qa]
 have v0:o (push (fun t:Fin kV×Z×Fin kQ=>(t.1,t.2.2)) (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y×Z)=>(z.1.2.2.1,z.2.2,z.1.1)) i)) = o (push (fun t:Fin kQ×Fin kU×Fin kV×X=>(t.1,t.2.2.1)) P):=by
  rw [T]
  have h:=j (fun t:Fin kQ×Fin kU×Fin kV×X=>(t.2.2.1,t.1))
  change o (push (fun z=>(z.1.2.2.1,z.1.1)) i)=_
  rw [h]
  have:push (fun t:Fin kQ×Fin kU×Fin kV×X=>(t.2.2.1,t.1)) P = push (_epc (Fin kQ) (Fin kV)) (push (fun t=>(t.1,t.2.2.1)) P):=by
    rw [T];rfl
  rw [this,qa]
 have h7:o (push (fun t:Fin kU×Fin kV×Fin kQ=>(t.1,t.2.2)) (push (fun t:Fin kQ×Fin kU×Fin kV×X=>(t.2.1,t.2.2.1,t.1)) P)) = o (push (fun t:Fin kQ×Fin kU×Fin kV×X=>(t.1,t.2.1)) P):=by
  rw [T]
  have:push (fun t:Fin kQ×Fin kU×Fin kV×X=>(t.2.1,t.1)) P = push (_epc (Fin kQ) (Fin kU)) (push (fun t=>(t.1,t.2.1)) P):=by
    rw [T];rfl
  change o (push (fun t:Fin kQ×Fin kU×Fin kV×X=>(t.2.1,t.1)) P)=_
  rw [this,qa]
 have h8:o (push (fun t:Fin kU×Fin kV×Fin kQ=>(t.2.1,t.2.2)) (push (fun t:Fin kQ×Fin kU×Fin kV×X=>(t.2.1,t.2.2.1,t.1)) P)) = o (push (fun t:Fin kQ×Fin kU×Fin kV×X=>(t.1,t.2.2.1)) P):=by
  rw [T]
  have:push (fun t:Fin kQ×Fin kU×Fin kV×X=>(t.2.2.1,t.1)) P = push (_epc (Fin kQ) (Fin kV)) (push (fun t=>(t.1,t.2.2.1)) P):=by
    rw [T];rfl
  change o (push (fun t:Fin kQ×Fin kU×Fin kV×X=>(t.2.2.1,t.1)) P)=_
  rw [this,qa]
 have g1:push (fun t:Fin kU×Y×Fin kQ=>t.2.2) (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y×Z)=>(z.1.2.1,z.2.1,z.1.1)) i) = push (fun t:Fin kQ×Fin kU×Fin kV×X=>t.1) P:=by
  rw [T];exact j (fun t=>t.1)
 have g2:push (fun t:Fin kV×Z×Fin kQ=>t.2.2) (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y×Z)=>(z.1.2.2.1,z.2.2,z.1.1)) i) = push (fun t:Fin kQ×Fin kU×Fin kV×X=>t.1) P:=by
  rw [T];exact j (fun t=>t.1)
 have g3:push (fun t:Fin kU×Fin kV×Fin kQ=>t.2.2) (push (fun t:Fin kQ×Fin kU×Fin kV×X=>(t.2.1,t.2.2.1,t.1)) P) = push (fun t:Fin kQ×Fin kU×Fin kV×X=>t.1) P:=by
  rw [T];rfl
 have g4:o (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y×Z)=>(z.1.2.1,z.2.1,z.1.1)) i) = o (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y×Z)=>((z.1.2.1,z.2.1),z.1.1)) i):=by
  let e:(Fin kU×Y×Fin kQ) ≃ ((Fin kU×Y)×Fin kQ):=(Equiv.prodAssoc _ _ _).symm
  have:push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y×Z)=>((z.1.2.1,z.2.1),z.1.1)) i = push e (push (fun z=>(z.1.2.1,z.2.1,z.1.1)) i):=by rw [T];rfl
  rw [this,qa]
 have g5:o (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y×Z)=>((z.1.1,z.1.2.1),z.2.1)) i) = o (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y×Z)=>((z.1.2.1,z.2.1),z.1.1)) i):=by
  let e:((Fin kQ×Fin kU)×Y) ≃ ((Fin kU×Y)×Fin kQ):=
    { toFun:=fun t=>((t.1.2,t.2),t.1.1)
      invFun:=fun t=>((t.2,t.1.1),t.1.2)
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl }
  have:push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y×Z)=>((z.1.2.1,z.2.1),z.1.1)) i = push e (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) i):=by rw [T];rfl
  rw [this,qa]
 have g6:o (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y×Z)=>(z.1.2.2.1,z.2.2,z.1.1)) i) = o (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y×Z)=>((z.1.2.2.1,z.2.2),z.1.1)) i):=by
  let e:(Fin kV×Z×Fin kQ) ≃ ((Fin kV×Z)×Fin kQ):=(Equiv.prodAssoc _ _ _).symm
  have:push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y×Z)=>((z.1.2.2.1,z.2.2),z.1.1)) i = push e (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) i):=by rw [T];rfl
  rw [this,qa]
 have g7:o (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y×Z)=>((z.1.1,z.1.2.2.1),z.2.2)) i) = o (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y×Z)=>((z.1.2.2.1,z.2.2),z.1.1)) i):=by
  let e:((Fin kQ×Fin kV)×Z) ≃ ((Fin kV×Z)×Fin kQ):=
    { toFun:=fun t=>((t.1.2,t.2),t.1.1)
      invFun:=fun t=>((t.2,t.1.1),t.1.2)
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl }
  have:push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y×Z)=>((z.1.2.2.1,z.2.2),z.1.1)) i = push e (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) i):=by rw [T];rfl
  rw [this,qa]
 have g8:o (push (fun t:Fin kQ×Fin kU×Fin kV×X=>(t.2.1,t.2.2.1,t.1)) P) = o (push (fun t:Fin kQ×Fin kU×Fin kV×X=>((t.2.1,t.2.2.1),t.1)) P):=by
  let e:(Fin kU×Fin kV×Fin kQ) ≃ ((Fin kU×Fin kV)×Fin kQ):=(Equiv.prodAssoc _ _ _).symm
  have:push (fun t:Fin kQ×Fin kU×Fin kV×X=>((t.2.1,t.2.2.1),t.1)) P = push e (push (fun t=>(t.2.1,t.2.2.1,t.1)) P):=by rw [T];rfl
  rw [this,qa]
 have e3:push Prod.snd (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y×Z)=>((z.1.1,z.1.2.1),z.2.1)) i) = qb KY pX:=by
  rw [T];funext y
  simp only [push,qb,KY,pX,i,_sp]
  trans ∑ q:Fin kQ,∑ u:Fin kU,∑ v:Fin kV,∑ x:X,P (q,u,v,x) * ∑ z:Z,W x (y,z)
  · refine _sr (fun q _=>_sr (fun u _=>
      _sr (fun v _=>_sr (fun x _=>?_))))
    rw [_ss y]
    · rw [_ms];refine _sr (fun z _=> by simp)
    · intro y' _ hne;refine _sz (fun z _=> by simp [hne])
    · exact _nu
  · trans ∑ x:X,(∑ q:Fin kQ,∑ u:Fin kU,∑ v:Fin kV,P (q,u,v,x)) * ∑ z:Z,W x (y,z)
    · trans ∑ x:X,∑ q:Fin kQ,∑ u:Fin kU,∑ v:Fin kV,P (q,u,v,x) * ∑ z:Z,W x (y,z)
      · symm;rw [_cm]
        refine _sr (fun q _=>?_)
        rw [_cm]
        refine _sr (fun u _=>?_)
        rw [_cm]
      · refine _sr (fun x _=>?_)
        simp_rw [← _sm]
    · refine _sr (fun x _=>?_)
      congr 1
      refine _sr (fun q _=>_sr (fun u _=>
        _sr (fun v _=> by rw [Finset.sum_ite_eq'];simp)))
 have e4:push Prod.snd (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y×Z)=>((z.1.1,z.1.2.2.1),z.2.2)) i) = qb KZ pX:=by
  rw [T];funext z
  simp only [push,qb,KZ,pX,i,_sp]
  trans ∑ q:Fin kQ,∑ u:Fin kU,∑ v:Fin kV,∑ x:X,P (q,u,v,x) * ∑ y:Y,W x (y,z)
  · refine _sr (fun q _=>_sr (fun u _=>
      _sr (fun v _=>_sr (fun x _=>?_))))
    rw [_ms]
    refine _sr (fun y _=>?_)
    rw [_ss z]
    · simp
    · intro z' _ hne;simp [hne]
    · exact _nu
  · trans ∑ x:X,(∑ q:Fin kQ,∑ u:Fin kU,∑ v:Fin kV,P (q,u,v,x)) * ∑ y:Y,W x (y,z)
    · trans ∑ x:X,∑ q:Fin kQ,∑ u:Fin kU,∑ v:Fin kV,P (q,u,v,x) * ∑ y:Y,W x (y,z)
      · symm;rw [_cm]
        refine _sr (fun q _=>?_)
        rw [_cm]
        refine _sr (fun u _=>?_)
        rw [_cm]
      · refine _sr (fun x _=>?_)
        simp_rw [← _sm]
    · refine _sr (fun x _=>?_)
      congr 1
      refine _sr (fun q _=>_sr (fun u _=>
        _sr (fun v _=> by rw [Finset.sum_ite_eq'];simp)))
 let qY:=push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y×Z)=>(z.2.1,z.1.1)) i
 let qZ:=push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y×Z)=>(z.2.2,z.1.1)) i
 let h1:=push (fun t:Fin kQ×Fin kU×Fin kV×X=>((t.2.1,t.2.2.1),t.1)) P
 let h2:=push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y×Z)=>((z.1.2.1,z.2.1),z.1.1)) i
 let h3:=push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y×Z)=>((z.1.2.2.1,z.2.2),z.1.1)) i
 have v1:push (fun t:Fin kU×Y×Fin kQ=>(t.2.1,t.2.2)) (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y×Z)=>(z.1.2.1,z.2.1,z.1.1)) i)=qY:=by
  rw [T];rfl
 have v2:push (fun t:Fin kV×Z×Fin kQ=>(t.2.1,t.2.2)) (push (fun z:(Fin kQ×Fin kU×Fin kV×X)×(Y×Z)=>(z.1.2.2.1,z.2.2,z.1.1)) i)=qZ:=by
  rw [T];rfl
 have h9:q8 W P = (1/2:G)*o (qb KY pX)+(1/2:G)*o (qb KZ pX) +(1/2:G)*o qY+(1/2:G)*o qZ+o h1-o h2-o h3:=by
  dsimp [q8,z9,zl]
  rw [u7,u8,u9,v0,h7,h8,g1,g2,g3,g4,g5,g6,g7,g8,e3,e4,v1,v2]
  ring
 let k:Fin kQ->G:=push (fun t:Fin kQ×Fin kU×Fin kV×X=>t.1) P
 have v3:push Prod.snd qY=k:=by rw [T];exact j (fun t=>t.1)
 have e0:push Prod.snd qZ=k:=by rw [T];exact j (fun t=>t.1)
 have g9:push Prod.snd h1=k:=by rw [T];rfl
 have k0:push Prod.snd h2=k:=by rw [T];exact j (fun t=>t.1)
 have k1:push Prod.snd h3=k:=by rw [T];exact j (fun t=>t.1)
 have e5:=zf (p:=qY) (qe r)
 have e6:=zf (p:=qZ) (qe r)
 have u4:=zf (p:=h1) (qe hP.1)
 have u5:=zf (p:=h2) (qe r)
 have u6:=zf (p:=h3) (qe r)
 rw [v3] at e5;rw [e0] at e6;rw [g9] at u4;rw [k0] at u5;rw [k1] at u6
 let Rq (q:Fin kQ):Fin kU×Fin kV×X->G:=fun t=>P (q,t.1,t.2.1,t.2.2)/k q
 have h5:∀ q,k q=∑ u:Fin kU,∑ v:Fin kV,∑ x:X,P (q,u,v,x):=by
  intro q;simp only [k,push,_sp]
  rw [_ss q]
  · simp
  · intro q' _ hne;refine _sz (fun _ _=>_sz (fun _ _=>
      _sz (fun _ _=> by simp [hne])))
  · exact _nu
 have g0:∀ q,k q≠0->qf (Rq q):=by
  intro q hq
  have k2:0<k q:=_lln (qe hP.1 q) (Ne.symm hq)
  refine ⟨fun t=>_dn (hP.1 _) (_lo k2),?_⟩
  dsimp [Rq];rw [← _sd,_sp]
  simp_rw [_sp]
  rw [← h5 q,_ds hq]
 have k3:∀ q,(fun uv:Fin kU×Fin kV=>h1 (uv,q)/k q) = push (fun t:Fin kU×Fin kV×X=>(t.1,t.2.1)) (Rq q):=by
  intro q;funext ⟨u,v⟩
  simp only [h1,push,Rq,_sp]
  rw [_ss q]
  · simp_rw [_sd]
    refine _sr (fun u' _=>_sr (fun v' _=>
      _sr (fun x _=> by
        by_cases h:(u',v')=(u,v)
        · simp [h]
        · have h':((u',v'),q)≠((u,v),q):=fun heq=>h (Prod.mk.inj heq).1;simp [h,h'])))
  · intro q' _ hne;refine _sz (fun u' _=>_sz (fun v' _=>
      _sz (fun x _=>?_)))
    have:((u',v'),q')≠((u,v),q):=fun h=>hne (Prod.mk.inj h).2;simp [this]
  · exact _nu
 have e1:∀ q,(fun y:Y=>qY (y,q)/k q) = qb KY (push (fun t:Fin kU×Fin kV×X=>t.2.2) (Rq q)):=by
  intro q;funext y
  simp only [qY,qb,KY,push,Rq,i,_sp]
  rw [_ss q]
  · trans (∑ u:Fin kU,∑ v:Fin kV,∑ x:X,P (q,u,v,x) * ∑ z:Z,W x (y,z))/k q
    · congr 1
      refine _sr (fun u _=>_sr (fun v _=>
        _sr (fun x _=>?_)))
      rw [_ss y]
      · rw [_ms];refine _sr (fun z _=> by simp)
      · intro y' _ hne;refine _sz (fun z _=>?_)
        have:(y',q)≠(y,q):=fun h=>hne (Prod.mk.inj h).1;simp [this]
      · exact _nu
    · rw [_sd];symm
      trans ∑ x:X,(∑ u:Fin kU,∑ v:Fin kV,P (q,u,v,x)/k q) * ∑ z:Z,W x (y,z)
      · refine _sr (fun x _=>?_)
        congr 1;refine _sr (fun u _=>_sr (fun v _=> by simp))
      · simp_rw [← _sd,div_mul_eq_mul_div,← _sd,_sm];congr 1;rw [_cm]
        refine _sr (fun u _=>?_)
        rw [_cm]
  · intro q' _ hne;refine _sz (fun u _=>_sz (fun v _=>
      _sz (fun x _=>_sz (fun y' _=>_sz (fun z _=>?_)))))
    have:(y',q')≠(y,q):=fun h=>hne (Prod.mk.inj h).2;simp [this]
  · exact _nu
 have e2:∀ q,(fun z:Z=>qZ (z,q)/k q) = qb KZ (push (fun t:Fin kU×Fin kV×X=>t.2.2) (Rq q)):=by
  intro q;funext z
  simp only [qZ,qb,KZ,push,Rq,i,_sp]
  rw [_ss q]
  · trans (∑ u:Fin kU,∑ v:Fin kV,∑ x:X,P (q,u,v,x) * ∑ y:Y,W x (y,z))/k q
    · congr 1
      refine _sr (fun u _=>_sr (fun v _=>
        _sr (fun x _=>?_)))
      rw [_ms];refine _sr (fun y _=>?_)
      rw [_ss z]
      · simp
      · intro z' _ hne;have:(z',q)≠(z,q):=fun h=>hne (Prod.mk.inj h).1;simp [this]
      · exact _nu
    · symm
      trans ∑ x:X,(∑ u:Fin kU,∑ v:Fin kV,P (q,u,v,x)/k q) * ∑ y:Y,W x (y,z)
      · refine _sr (fun x _=>?_)
        congr 1;refine _sr (fun u _=>_sr (fun v _=> by simp))
      · simp_rw [← _sd,div_mul_eq_mul_div,← _sd,_sm];congr 1;rw [_cm]
        refine _sr (fun u _=>?_)
        rw [_cm]
  · intro q' _ hne;refine _sz (fun u _=>_sz (fun v _=>
      _sz (fun x _=>_sz (fun y _=>_sz (fun z' _=>?_)))))
    have:(z',q')≠(z,q):=fun h=>hne (Prod.mk.inj h).2;simp [this]
  · exact _nu
 have u0:∀ q,(fun uy:Fin kU×Y=>h2 (uy,q)/k q) = qc KY (push (fun t:Fin kU×Fin kV×X=>(t.1,t.2.2)) (Rq q)):=by
  intro q;funext ⟨u,y⟩
  simp only [h2,qc,KY,push,Rq,i,_sp]
  rw [_ss q]
  · trans (∑ v:Fin kV,∑ x:X,P (q,u,v,x) * ∑ z:Z,W x (y,z))/k q
    · congr 1;rw [_ss u]
      · refine _sr (fun v _=>_sr (fun x _=>?_))
        rw [_ss y]
        · rw [_ms];refine _sr (fun z _=> by simp)
        · intro y' _ hne;refine _sz (fun z _=>?_)
          have:((u,y'),q)≠((u,y),q):=fun h=>hne (Prod.mk.inj (Prod.mk.inj h).1).2;simp [this]
        · exact _nu
      · intro u' _ hne;refine _sz (fun v _=>_sz (fun x _=>
          _sz (fun y' _=>_sz (fun z _=>?_))))
        have:((u',y'),q)≠((u,y),q):=fun h=>hne (Prod.mk.inj (Prod.mk.inj h).1).1;simp [this]
      · exact _nu
    · symm
      trans ∑ x:X,(∑ v:Fin kV,P (q,u,v,x)/k q) * ∑ z:Z,W x (y,z)
      · refine _sr (fun x _=>?_)
        congr 1;rw [_ss u]
        · refine _sr (fun v _=>?_)
          rw [_ss x]
          · simp
          · intro x' _ hne;have:(u,x')≠(u,x):=fun h=>hne (Prod.mk.inj h).2;simp [this]
          · exact _nu
        · intro u' _ hne;refine _sz (fun v _=>_sz (fun x' _=>?_))
          have:(u',x')≠(u,x):=fun h=>hne (Prod.mk.inj h).1;simp [this]
        · exact _nu
      · simp_rw [← _sd,div_mul_eq_mul_div,← _sd,_sm];congr 1;rw [_cm]
  · intro q' _ hne;refine _sz (fun u' _=>_sz (fun v _=>
      _sz (fun x _=>_sz (fun y' _=>_sz (fun z _=>?_)))))
    have:((u',y'),q')≠((u,y),q):=fun h=>hne (Prod.mk.inj h).2;simp [this]
  · exact _nu
 have u1:∀ q,(fun vz:Fin kV×Z=>h3 (vz,q)/k q) = qc KZ (push (fun t:Fin kU×Fin kV×X=>(t.2.1,t.2.2)) (Rq q)):=by
  intro q;funext ⟨v,z⟩
  simp only [h3,qc,KZ,push,Rq,i,_sp]
  rw [_ss q]
  · trans (∑ u:Fin kU,∑ x:X,P (q,u,v,x) * ∑ y:Y,W x (y,z))/k q
    · congr 1
      refine _sr (fun u _=>?_)
      rw [_ss v]
      · refine _sr (fun x _=>?_)
        rw [_ms];refine _sr (fun y _=>?_)
        rw [_ss z]
        · simp
        · intro z' _ hne;have:((v,z'),q)≠((v,z),q):=fun h=>hne (Prod.mk.inj (Prod.mk.inj h).1).2;simp [this]
        · exact _nu
      · intro v' _ hne;refine _sz (fun x _=>
          _sz (fun y _=>_sz (fun z' _=>?_)))
        have:((v',z'),q)≠((v,z),q):=fun h=>hne (Prod.mk.inj (Prod.mk.inj h).1).1;simp [this]
      · exact _nu
    · symm
      trans ∑ x:X,(∑ u:Fin kU,P (q,u,v,x)/k q) * ∑ y:Y,W x (y,z)
      · refine _sr (fun x _=>?_)
        congr 1
        refine _sr (fun u _=>?_)
        rw [_ss v]
        · rw [_ss x]
          · simp
          · intro x' _ hne;have:(v,x')≠(v,x):=fun h=>hne (Prod.mk.inj h).2;simp [this]
          · exact _nu
        · intro v' _ hne;refine _sz (fun x' _=>?_)
          have:(v',x')≠(v,x):=fun h=>hne (Prod.mk.inj h).1;simp [this]
        · exact _nu
      · simp_rw [← _sd,div_mul_eq_mul_div,← _sd,_sm];congr 1;rw [_cm]
  · intro q' _ hne;refine _sz (fun u _=>_sz (fun v' _=>
      _sz (fun x _=>_sz (fun y _=>_sz (fun z' _=>?_)))))
    have:((v',z'),q')≠((v,z),q):=fun h=>hne (Prod.mk.inj h).2;simp [this]
  · exact _nu
 have u2:∑ q:Fin kQ,k q*(∑ x:X,push (fun t:Fin kU×Fin kV×X=>t.2.2) (Rq q) x*a x) = ∑ x:X,pX x*a x:=by
  trans ∑ q:Fin kQ,∑ x:X,(∑ u:Fin kU,∑ v:Fin kV,P (q,u,v,x))*a x
  · refine _sr (fun q _=>?_)
    by_cases hq:k q=0
    · rw [hq,zero_mul];symm
      refine _sz (fun x _=>?_)
      have h0:∑ u:Fin kU,∑ v:Fin kV,P (q,u,v,x)=0:=by
        have a0:∑ u:Fin kU,∑ v:Fin kV,P (q,u,v,x)<=k q:=by
          rw [h5 q]
          refine _sl (fun u _=>_sl (fun v _=>?_))
          exact Finset.single_le_sum (f:=fun x'=>P (q,u,v,x')) (fun _ _=>hP.1 _) (_mu x)
        exact _la (by linarith) (_sn (fun _ _=>_sn (fun _ _=>hP.1 _)))
      rw [h0,zero_mul]
    · rw [_ms]
      refine _sr (fun x _=>?_)
      have e9:push (fun t:Fin kU×Fin kV×X=>t.2.2) (Rq q) x = (∑ u:Fin kU,∑ v:Fin kV,P (q,u,v,x))/k q:=by
        simp only [push,Rq,_sp];simp_rw [_sd]
        refine _sr (fun u _=>_sr (fun v _=> by
          rw [Finset.sum_ite_eq'];simp))
      rw [e9];field_simp [hq]
  · rw [_cm]
    refine _sr (fun x _=>?_)
    rw [← _sm];congr 1;simp only [pX,push,_sp]
    refine _sr (fun q _=>_sr (fun u _=>
      _sr (fun v _=> by simp)))
 have h4 : (1/2:G)*o qY+(1/2:G)*o qZ+o h1-o h2-o h3 +∑ x:X,pX x*a x = ∑ q:Fin kQ,k q*qo KY KZ a (Rq q):=by
  rw [e5,e6,u4,u5,u6,← u2]
  have h6 : (1/2:G)*(o k + ∑ q:Fin kQ,k q*o (fun y=>qY (y,q)/k q)) +(1/2:G)*(o k + ∑ q:Fin kQ,k q*o (fun z=>qZ (z,q)/k q)) +(o k + ∑ q:Fin kQ,k q*o (fun uv=>h1 (uv,q)/k q)) -(o k + ∑ q:Fin kQ,k q*o (fun uy=>h2 (uy,q)/k q)) -(o k + ∑ q:Fin kQ,k q*o (fun vz=>h3 (vz,q)/k q)) +∑ q:Fin kQ,k q*(∑ x:X,push (fun t:Fin kU×Fin kV×X=>t.2.2) (Rq q) x*a x) = ∑ q:Fin kQ,k q*qo KY KZ a (Rq q):=by
    simp_rw [e1,e2,k3,u0,u1];dsimp [qo]
    trans ∑ q:Fin kQ,((1/2:G)*(k q*o (qb KY (push (fun t=>t.2.2) (Rq q)))) +(1/2:G)*(k q*o (qb KZ (push (fun t=>t.2.2) (Rq q)))) +k q*o (push (fun t=>(t.1,t.2.1)) (Rq q)) -k q*o (qc KY (push (fun t=>(t.1,t.2.2)) (Rq q))) -k q*o (qc KZ (push (fun t=>(t.2.1,t.2.2)) (Rq q))) +k q*(∑ x:X,push (fun t=>t.2.2) (Rq q) x*a x))
    · rw [_sa,_ssb,_ssb,_sa,_sa,← _ms,← _ms];ring
    · refine _sr (fun q _=> by ring)
  exact h6
 have u3:∑ q:Fin kQ,k q*qo KY KZ a (Rq q)<=B0:=by
  calc
    (∑ q:Fin kQ,k q*qo KY KZ a (Rq q)) ≤ ∑ q:Fin kQ,k q*B0:=by
        refine _sl (fun q _=>?_)
        by_cases hq:k q=0
        · simp [hq]
        · exact _ml (e7 (Rq q) (g0 q hq)) (qe hP.1 q)
    _ = (∑ q:Fin kQ,k q)*B0:=(_sm _ _ _).symm
    _ = B0:=by rw [wd,hP.2,_om]
 linarith [h9,h4,u3]
noncomputable def qbd {X Y Z:Type*} [FT X] [FT Y] [FT Z] (KY:X->Y->G) (KZ:X->Z->G) (a:X->G) (p:X->G):G:= (1/2:G)*(o (qb KY p)-o (qb KZ p)) +∑ x:X,p x*(a x-o (KY x))
lemma qaj {ι W:Type*} [FT ι] [FT W] {w:ι -> G} (hw:qf w) {q:ι -> W->G} (hq:∀ i w',0<=q i w') : ∑ i:ι,w i*o (q i)<=o (fun w'=> ∑ i:ι,w i*q i w'):=by
 classical
 have h2:∀ (s:Finset ι),(0 < ∑ i ∈ s,w i)->
   let b:=∑ i ∈ s,w i
   ∑ i ∈ s,(w i/b)*o (q i)<=o (fun w'=> ∑ i ∈ s,(w i/b)*q i w'):=by
  intro s
  induction s using Finset.induction_on with
  | empty=>intro h;simp at h
  | @insert k s hks ih=>
   intro hpos;rw [Finset.sum_insert hks] at hpos ⊢;set b:=∑ i ∈ s,w i;set r:=w k+b
   by_cases hWs0:b=0
   · have e:0<w k:=(by linarith);have v:r=w k:=by dsimp [r];linarith
     have x:∀ i ∈ s,w i=0:=fun i hi=>
      _la (by have:=Finset.single_le_sum (fun j _=>hw.1 j) hi;linarith) (hw.1 i)
     have h4:(w k/r)*o (q k) + ∑ i ∈ s,(w i/r)*o (q i)=o (q k):=by
      rw [_sz (fun i hi=> by simp [x i hi]),_az,v,_ds (_ng e),_om]
     have h5:(fun w'=>(w k/r)*q k w' + ∑ i ∈ s,(w i/r)*q i w')=q k:=by
      funext w';rw [_sz (fun i hi=> by simp [x i hi]),_az,v,_ds (_ng e),_om]
     simp only [Finset.sum_insert hks];rw [h4,h5]
   · have a:0<b:=_lln (_sn (fun i _=>hw.1 i)) (Ne.symm hWs0)
     let z:W->G:=fun w'=> ∑ i ∈ s,(w i/b)*q i w'
     have h0:∀ w',0<=z w':=fun w'=>
      _sn (fun i _=>_mn (_dn (hw.1 i) (_lo a)) (hq i w'))
     let t:=b/r
     have h7:0<=t:=_dn (_lo a) (_lo hpos);have h8:t<=1:=(div_le_one hpos).mpr (by dsimp [r];linarith [hw.1 k])
     have h1:1-t=w k/r:=by
      have h6:r=w k+b:=rfl;dsimp [t];rw [one_sub_div (_ng hpos),h6];congr 1;ring
     have h3:(fun w'=>(w k/r)*q k w' + ∑ i ∈ s,(w i/r)*q i w') = fun w'=>(1-t)*q k w' + t*z w':=by
      funext w';rw [h1];congr 1;dsimp [t,z];rw [_ms]
      refine _sr (fun i _=>?_)
      field_simp [_ng a,_ng hpos]
     have h9:=j7 (hq k) h0 h7 h8;have g1:=ih a;simp only [Finset.sum_insert hks];rw [h3]
     have y:(w k/r)*o (q k) + ∑ i ∈ s,(w i/r)*o (q i) = (1-t)*o (q k)+t * ∑ i ∈ s,(w i/b)*o (q i):=by
      rw [h1,_ms];congr 1
      refine _sr (fun i _=>?_)
      dsimp [t];field_simp [_ng a,_ng hpos]
     rw [y];have g0:(1-t)*o (q k)+t * ∑ i ∈ s,(w i/b)*o (q i)<= (1-t)*o (q k)+t*o z:=(by gcongr);linarith
 have:=h2 Finset.univ (by rw [hw.2];norm_num)
 simpa only [hw.2,div_one] using this
lemma vs {V X Z:Type*} [FT V] [FT X] [FT Z] {KZ:X->Z->G} (y:∀ x z,0<=KZ x z) (k:∀ x,∑ z:Z,KZ x z=1) {a:V×X->G} (e:qf a) : ∑ x:X,push Prod.snd a x*o (KZ x)<= o (qc KZ a)-o (push Prod.fst a):=by
 classical
 let j:V×Z->G:=qc KZ a
 have q:∀ vz,0<=j vz:=fun vz=>
  _sn (fun x _=>_mn (e.1 _) (y x vz.2))
 let b:Z×V->G:=fun zv=>j (zv.2,zv.1)
 have h1:o j=o b:=by
  have:b=push (_epc V Z) j:=by
    funext ⟨z,v⟩;rw [zb];rfl
  rw [this,qa]
 have h4:push Prod.snd b=push Prod.fst a:=by
  funext v;simp only [push,b,j,qc,_sp]
  trans ∑ z:Z,∑ x:X,a (v,x)*KZ x z
  · rw [_cm];rw [_ss v]
    · simp
    · intro v' _ hne;refine _sz (fun z _=> by simp [hne])
    · exact _nu
  · rw [_cm]
    trans ∑ x:X,a (v,x)
    · refine _sr (fun x _=> by rw [← _ms,k x,_mo])
    · symm
      rw [_ss v]
      · simp
      · intro v' _ hne;refine _sz (fun x _=> by simp [hne])
      · exact _nu
 have r:=zf (p:=b) (fun zv=>q (zv.2,zv.1));rw [h4] at r;rw [h1,r]
 have h:∀ v,push Prod.fst a v=∑ x:X,a (v,x):=by
  intro v;simp only [push,_sp];rw [_ss v]
  · simp
  · intro v' _ hne;refine _sz (fun x _=> by simp [hne])
  · exact _nu
 have h2:∑ x:X,push Prod.snd a x*o (KZ x) = ∑ v:V,push Prod.fst a v *(if push Prod.fst a v=0 then 0 else ∑ x:X,(a (v,x)/push Prod.fst a v)*o (KZ x)):=by
  trans ∑ v:V,∑ x:X,a (v,x)*o (KZ x)
  · rw [_cm];refine _sr (fun x _=>?_)
    rw [← _sm];congr 1;simp only [push,_sp]
    refine _sr (fun v _=> by simp)
  · refine _sr (fun v _=>?_)
    by_cases hv:push Prod.fst a v=0
    · rw [if_pos hv,hv,zero_mul]
      refine _sz (fun x _=>?_)
      have h0:a (v,x)=0:=_la (by
        have:=Finset.single_le_sum (f:=fun x'=>a (v,x')) (fun _ _=>e.1 _) (_mu x);rw [← h v] at this;linarith) (e.1 _)
      rw [h0,zero_mul]
    · rw [if_neg hv,_ms]
      refine _sr (fun x _=> by field_simp [hv])
 have h5:∑ v:V,push Prod.fst a v *(if push Prod.fst a v=0 then 0 else ∑ x:X,(a (v,x)/push Prod.fst a v)*o (KZ x))<= ∑ v:V,push Prod.fst a v*o (fun z=>b (z,v)/push Prod.fst a v):=by
  refine _sl (fun v _=>?_)
  by_cases hv:push Prod.fst a v=0
  · simp [hv]
  · rw [if_neg hv];have i:0<push Prod.fst a v:=_lln (qe e.1 v) (Ne.symm hv)
    refine _ml ?_ (_lo i)
    let w:X->G:=fun x=>a (v,x)/push Prod.fst a v
    have hw:qf w:=⟨fun x=>_dn (e.1 _) (_lo i),by dsimp [w];rw [← _sd,← h v,_ds hv]⟩
    have t:=qaj hw y
    have h3:(fun z:Z=> ∑ x:X,w x*KZ x z)=fun z=>b (z,v)/push Prod.fst a v:=by
      funext z;dsimp [w,b,j,qc];rw [_sd]
      refine _sr (fun x _=> by ring)
    rw [h3] at t;exact t
 linarith
lemma kw {U V X Y Z:Type*} [FT U] [FT V] [FT X] [FT Y] [FT Z] {KY:X->Y->G} {KZ:X->Z->G} (_hKY:∀ x y,0<=KY x y) (h0:∀ x,∑ y:Y,KY x y=1) (h4:∀ x z,0<=KZ x z) (h1:∀ x,∑ z:Z,KZ x z=1) (a:X->G) {R:U×V×X->G} (hR:qf R) :
  let pX:=push (fun t:U×V×X=>t.2.2) R
  let pUY:=qc KY (push (fun t:U×V×X=>(t.1,t.2.2)) R)
  qo KY KZ a R<=qbd KZ KY a pX+z9 pUY:=by
 classical
 intro pX pUY
 let b:=push (fun t:U×V×X=>(t.1,t.2.1)) R
 let h2:=push (fun t:U×V×X=>(t.2.1,t.2.2)) R
 have i:qf b:=qk hR
 have j:qf h2:=qk hR
 have h:0<=z9 b:=kh i
 have h5:=vs h4 h1 j
 have k:push Prod.snd h2=pX:=by rw [T];rfl
 have q:push Prod.fst b=push Prod.fst pUY:=by
  funext u
  have hL:push Prod.fst b u=push (fun t:U×V×X=>t.1) R u:=by
   dsimp [b];rw [T];rfl
  have h6:push Prod.fst pUY u=push (fun t:U×V×X=>t.1) R u:=by
   change ∑ uy:U×Y,(if uy.1=u then pUY uy else 0)=_
   rw [_sp,_ss u]
   · simp only [↓reduceIte];dsimp [pUY,qc];rw [_cm]
     trans ∑ x:X,push (fun t:U×V×X=>(t.1,t.2.2)) R (u,x)
     · refine _sr (fun x _=> by rw [← _ms,h0 x,_mo])
     · have h3:push Prod.fst (push (fun t:U×V×X=>(t.1,t.2.2)) R) u = push (fun t:U×V×X=>t.1) R u:= congrFun (T (Prod.fst:U×X->U) (fun t:U×V×X=>(t.1,t.2.2)) R) u;rw [← h3];dsimp [push];rw [_sp];rw [_ss u]
       · simp
       · intro u' _ hne;refine _sz (fun x _=> by simp [hne])
       · exact _nu
   · intro u' _ hne;refine _sz (fun y _=> by simp [hne])
   · exact _nu
  rw [hL,h6]
 have r:push Prod.snd b=push Prod.fst h2:=by
  dsimp [b,h2];rw [T,T];rfl
 have v:push Prod.snd pUY=qb KY pX:= zm KY R (fun t=>(t.1,t.2.2))
 rw [k] at h5
 dsimp [z9] at h
 dsimp [qo,qbd,z9]
 change (1/2:G)*o (qb KY pX)+(1/2:G)*o (qb KZ pX) +o b-o pUY-o (qc KZ h2) + ∑ x,pX x*a x<= (1/2:G)*(o (qb KZ pX)-o (qb KY pX)) +∑ x,pX x*(a x-o (KZ x))+(o (push Prod.fst pUY)+o (push Prod.snd pUY)-o pUY)
 rw [← q,v]
 have e:∑ x:X,pX x*(a x-o (KZ x)) = (∑ x:X,pX x*a x) - ∑ x:X,pX x*o (KZ x):=by
  rw [← _ssb];refine _sr (fun x _=> by ring)
 rw [e]
 rw [r] at h
 linarith
lemma j4 {V X Y Z:Type*} [FT V] [FT X] [FT Y] [FT Z] {KY:X->Y->G} {KZ:X->Z->G} (q:∀ x y,0<=KY x y) (b:∀ x,∑ y:Y,KY x y=1) (r:∀ x z,0<=KZ x z) (j:∀ x,∑ z:Z,KZ x z=1) (a:X->G) {R:Fin 1×V×X->G} (hR:qf R) : qo KY KZ a R<=qbd KZ KY a (push (fun t:Fin 1×V×X=>t.2.2) R):=by
 have h:=kw q b r j a hR
 have h0:z9 (qc KY (push (fun t:Fin 1×V×X=>(t.1,t.2.2)) R))=0:=by
  let i:=qc KY (push (fun t:Fin 1×V×X=>(t.1,t.2.2)) R)
  have h1:o (push Prod.fst i)=0:=by
   have v:push Prod.fst i 0=1:=by
    have k:∑ u:Fin 1,push Prod.fst i u=1:=by
     rw [wd];rw [_sp]
     trans ∑ u:Fin 1,∑ x:X,push (fun t:Fin 1×V×X=>(t.1,t.2.2)) R (u,x)
     · refine _sr (fun u _=>?_)
       dsimp [i,qc];rw [_cm]
       refine _sr (fun x _=> by rw [← _ms,b x,_mo])
     · rw [← _sp,wd,hR.2]
    simpa [Fin.sum_univ_one] using k
   simp [o,v]
  have h2:o (push Prod.snd i)=o i:=by
   let e:(Fin 1×Y) ≃ Y:=Equiv.uniqueProd Y (Fin 1)
   have:push Prod.snd i=push e i:=rfl;rw [this,qa]
  dsimp [z9];rw [h1,h2];ring
 linarith
lemma v5 {V X Y:Type*} [FT V] [FT X] [FT Y] {KY:X->Y->G} {c_lo c_hi:G} (a:0<c_lo) (g0:∀ x y,c_lo<=KY x y) (k0:∀ x y,KY x y<=c_hi) (v:∀ x,∑ y:Y,KY x y=1) {R:I×V×X->G} (hR:qf R) :
   let pUY:=qc KY (push (fun t:I×V×X=>(t.1,t.2.2)) R)
   let pU0:=push (fun t:I×V×X=>t.1) R 0
   z9 pUY<=pU0*log (c_hi/c_lo):=by
 classical
 intro pUY pU0
 have k1:∀ x y,0<=KY x y:=fun x y=>_lt (_lo a) (g0 x y)
 have i:∀ uy,0<=pUY uy:=zc k1 (fun t:I×V×X=>(t.1,t.2.2)) hR.1
 let b:I->G:=push Prod.fst pUY
 let pY:Y->G:=push Prod.snd pUY
 have q:∀ u:I,b u=push (fun t:I×V×X=>t.1) R u:=by
   intro u
   dsimp only [b,push]
   rw [_sp,_ss u]
   · simp only [↓reduceIte];dsimp [pUY,qc];rw [_cm]
     trans ∑ x:X,push (fun t:I×V×X=>(t.1,t.2.2)) R (u,x)
     · refine _sr (fun x _=> by rw [← _ms,v x,_mo])
     · have k3:push Prod.fst (push (fun t:I×V×X=>(t.1,t.2.2)) R) u = push (fun t:I×V×X=>t.1) R u:= congrFun (T (Prod.fst:I×X->I) (fun t:I×V×X=>(t.1,t.2.2)) R) u
       change _ = push (fun t:I×V×X=>t.1) R u
       rw [← k3];dsimp [push];rw [_sp];rw [_ss u]
       · simp
       · intro u' _ hne;refine _sz (fun x _=> by simp [hne])
       · exact _nu
   · intro u' _ hne;refine _sz (fun y _=> by simp [hne])
   · exact _nu
 have g3:b 0+b 1=1:=by
   have:=wd (fun t:I×V×X=>t.1) R
   rw [hR.2,_f2] at this
   rw [q 0,q 1];exact this
 have j:∀ (r:Y->G),(∀ y,0<r y)->(∑ y:Y,r y=1)-> z9 pUY<= ∑ u:I,b u*(if b u=0 then 0 else klN (fun y=>pUY (u,y)/b u) r):=by
   intro r hr_pos hr_sum
   let z:Y×I->G:=fun yu=>pUY (yu.2,yu.1)
   have g4:=zf (p:=z) (fun yu=>i (yu.2,yu.1))
   have u7:o pUY=o z:=by
     have:z=push (_epc (I) Y) pUY:=(by funext ⟨y,u⟩;rw [zb];rfl);rw [this,qa]
   have u3:push Prod.snd z=b:=by
     funext u;dsimp [z,b,push];rw [_sp,_sp,_cm]
   rw [u3] at g4
   have h6:qf pY:=by
     refine ⟨qe i,?_⟩
     rw [wd];dsimp [pUY];rw [← wd Prod.fst pUY,_f2];exact g3
   have u0:0<=klN pY r:=xo h6.1 (fun y=>_lo (hr_pos y)) (fun y hy=>_ab hy (_ng (hr_pos y))) (by rw [h6.2,hr_sum])
   have k2:∑ y:Y,pY y*log (r y) = ∑ u:I,b u*(if b u=0 then 0 else ∑ y:Y,(pUY (u,y)/b u)*log (r y)):=by
     trans ∑ u:I,∑ y:Y,pUY (u,y)*log (r y)
     · rw [_cm];refine _sr (fun y _=>?_)
       rw [← _sm];congr 1;simp only [pY,push,_sp]
       refine _sr (fun u _=> by rw [Finset.sum_ite_eq'];simp)
     · refine _sr (fun u _=>?_)
       by_cases hu:b u=0
       · rw [if_pos hu,hu,zero_mul]
         refine _sz (fun y _=>?_)
         have h0:pUY (u,y)=0:=_la (by
          have:=qaq i (f:=Prod.fst) (u,y);dsimp [b] at hu;linarith) (i _)
         rw [h0,zero_mul]
       · rw [if_neg hu,_ms]
         refine _sr (fun y _=> by field_simp [hu])
   have h7:∀ u:I,b u≠0-> klN (fun y=>pUY (u,y)/b u) r = - o (fun y=>pUY (u,y)/b u) - ∑ y:Y,(pUY (u,y)/b u)*log (r y):=by
     intro u hu;dsimp [klN,o,negMulLog];rw [← _sng,← _ssb]
     refine _sr (fun y _=>?_)
     by_cases h0:pUY (u,y)/b u=0
     · simp [h0]
     · rw [if_neg h0,_ld h0 (_ng (hr_pos y))];ring
   have h4:klN pY r=- o pY - ∑ y:Y,pY y*log (r y):=by
     dsimp [klN,o,negMulLog];rw [← _sng,← _ssb]
     refine _sr (fun y _=>?_)
     by_cases h0:pY y=0
     · simp [h0]
     · rw [if_neg h0,_ld h0 (_ng (hr_pos y))];ring
   have g5 : ∑ u:I,b u*(if b u=0 then 0 else klN (fun y=>pUY (u,y)/b u) r) = -(∑ u:I,b u*o (fun y=>z (y,u)/b u)) - ∑ y:Y,pY y*log (r y):=by
     rw [k2,← _sng,← _ssb]
     refine _sr (fun u _=>?_)
     by_cases hu:b u=0
     · simp [hu]
     · rw [if_neg hu,if_neg hu,h7 u hu];dsimp [z];ring
   dsimp [z9]
   change o b+o pY-o pUY<=_
   rw [u7,g4,g5]
   linarith [u0,h4]
 have e:∀ (u:I),b u≠0-> (∀ y:Y,c_lo<=pUY (u,y)/b u/\pUY (u,y)/b u<=c_hi)/\ ∑ y:Y,pUY (u,y)/b u=1:=by
   intro u hu
   have g1:0<b u:=_lln (qe i u) (Ne.symm hu)
   have h2:∑ x:X,push (fun t:I×V×X=>(t.1,t.2.2)) R (u,x)=b u:=by
     have h1:b u=∑ y:Y,pUY (u,y):=by
       simp only [b,push,_sp];rw [_ss u]
       · simp
       · intro u' _ hne;refine _sz (fun y _=> by simp [hne])
       · exact _nu
     rw [h1];dsimp [pUY,qc];rw [_cm]
     refine _sr (fun x _=> by rw [← _ms,v x,_mo])
   refine ⟨fun y=>?_,?_⟩
   · have u8:c_lo*b u<=pUY (u,y):=by
       rw [← h2,_ms];dsimp [pUY,qc]
       refine _sl (fun x _=>?_)
       rw [mul_comm c_lo];exact _ml (g0 x y) (qe hR.1 _)
     have u9:pUY (u,y)<=c_hi*b u:=by
       rw [← h2,_ms];dsimp [pUY,qc]
       refine _sl (fun x _=>?_)
       rw [mul_comm c_hi];exact _ml (k0 x y) (qe hR.1 _)
     exact ⟨(le_div_iff₀ g1).mpr u8,(div_le_iff₀ g1).mpr u9⟩
   · rw [← _sd];dsimp [pUY,qc];rw [_cm]
     have:∑ x:X,∑ y:Y,push (fun t:I×V×X=>(t.1,t.2.2)) R (u,x)*KY x y=b u:=by
       rw [← h2];refine _sr (fun x _=> by rw [← _ms,v x,_mo])
     rw [this,_ds hu]
 by_cases hu0:b 0=0
 ·
   have g2:b 1≠0:=by linarith
   obtain ⟨h9,u1⟩:=e 1 g2
   have h:=j (fun y=>pUY (1,y)/b 1) (fun y=>_lll a (h9 y).1) u1
   rw [_f2,hu0,zero_mul,zero_add,if_neg g2] at h
   have h8:klN (fun y=>pUY (1,y)/b 1) (fun y=>pUY (1,y)/b 1)=0:=by
     dsimp [klN];refine _sz (fun y _=>?_)
     have k:0<pUY (1,y)/b 1:=_lll a (h9 y).1;rw [if_neg (_ng k),_ds (_ng k),Real.log_one,mul_zero]
   rw [h8,mul_zero] at h
   have g6:pU0=0:=by
     have:=q 0;dsimp [pU0];linarith
   rw [g6,zero_mul];exact h
 · by_cases g2:b 1=0
   ·
     obtain ⟨h5,u2⟩:=e 0 hu0;have h:=j (fun y=>pUY (0,y)/b 0) (fun y=>_lll a (h5 y).1) u2;rw [_f2,g2,zero_mul,_az,if_neg hu0] at h
     have h8:klN (fun y=>pUY (0,y)/b 0) (fun y=>pUY (0,y)/b 0)=0:=by
       dsimp [klN];refine _sz (fun y _=>?_)
       have k:0<pUY (0,y)/b 0:=_lll a (h5 y).1;rw [if_neg (_ng k),_ds (_ng k),Real.log_one,mul_zero]
     rw [h8,mul_zero] at h
     have g7:0<=log (c_hi/c_lo):=by
       have u4:Nonempty Y:=by
         by_contra hemp;rw [not_nonempty_iff] at hemp
         have:∑ y:Y,pUY (0,y)/b 0=0:=_sz (fun y _=>isEmptyElim y);linarith
       obtain ⟨y₀⟩:=u4;have u5:c_lo<=c_hi:=_lt (h5 y₀).1 (h5 y₀).2;exact Real.log_nonneg ((one_le_div a).mpr u5)
     have g8:0<=pU0:=qe hR.1 0;exact _lt h (_mn g8 g7)
   ·
     obtain ⟨h5,u2⟩:=e 0 hu0;obtain ⟨h9,u1⟩:=e 1 g2;have h:=j (fun y=>pUY (1,y)/b 1) (fun y=>_lll a (h9 y).1) u1;rw [_f2,if_neg hu0,if_neg g2] at h
     have u6:klN (fun y=>pUY (1,y)/b 1) (fun y=>pUY (1,y)/b 1)=0:=by
       dsimp [klN];refine _sz (fun y _=>?_)
       have k:0<pUY (1,y)/b 1:=_lll a (h9 y).1;rw [if_neg (_ng k),_ds (_ng k),Real.log_one,mul_zero]
     rw [u6,mul_zero,_az] at h
     have h8:klN (fun y=>pUY (0,y)/b 0) (fun y=>pUY (1,y)/b 1)<=log (c_hi/c_lo):=by
       dsimp [klN]
       calc
         (∑ y:Y,(if pUY (0,y)/b 0=0 then 0 else (pUY (0,y)/b 0)*log ((pUY (0,y)/b 0)/(pUY (1,y)/b 1)))) ≤ ∑ y:Y,(pUY (0,y)/b 0)*log (c_hi/c_lo):=by
           refine _sl (fun y _=>?_)
           have h3:0<pUY (0,y)/b 0:=_lll a (h5 y).1;have g9:0<pUY (1,y)/b 1:=_lll a (h9 y).1;rw [if_neg (_ng h3)]
           refine _ml ?_ (_lo h3)
           refine _ll (_dp h3 g9) ?_
           exact div_le_div₀ (_lt (_lo a) (_lt (h5 y).1 (h5 y).2)) (h5 y).2 a (h9 y).1
         _ = (∑ y:Y,pUY (0,y)/b 0)*log (c_hi/c_lo):=(_sm _ _ _).symm
         _ = log (c_hi/c_lo):=by rw [u2,_om]
     dsimp only [pU0];rw [← q 0];exact _lt h (_ml h8 (qe i 0))
def qu:O ≃ O where
 toFun:=fun x=> match x with | 0=>0 | 1=>2 | 2=>1
 invFun:=fun x=> match x with | 0=>0 | 1=>2 | 2=>1
 left_inv:=fun x=> by fin_cases x <;> rfl
 right_inv:=fun x=> by fin_cases x <;> rfl
lemma q9 (x:O):qu (qu x)=x:=by fin_cases x <;> rfl
def qbw:I ≃ I where
 toFun:=fun i=> match i with | 0=>1 | 1=>0
 invFun:=fun i=> match i with | 0=>1 | 1=>0
 left_inv:=fun i=> by fin_cases i <;> rfl
 right_inv:=fun i=> by fin_cases i <;> rfl
def kt (g:Bool×Bool×Bool) (f:I×I->O):I×I->O:= fun uv=>
 let u1:=if g.1 then qbw uv.1 else uv.1
 let v1:=if g.2.1 then qbw uv.2 else uv.2
 if g.2.2 then qu (f (v1,u1)) else f (u1,v1)
def ki (g:Bool×Bool×Bool) (p:I×I->G):I×I->G:= fun uv=>
 let u1:=if g.1 then qbw uv.1 else uv.1
 let v1:=if g.2.1 then qbw uv.2 else uv.2
 if g.2.2 then p (v1,u1) else p (u1,v1)
def ku (a b c d:O):I×I->O
 | (0,0)=>a
 | (0,1)=>b
 | (1,0)=>c
 | (1,1)=>d
def qed:I×I->O:=ku 0 0 1 2
def qee:I×I->O:=ku 0 1 1 2
def qdx:I×I->O:=ku 0 1 2 0
def qef:I×I->O:=ku 0 1 2 1
def qeg:I×I->O:=ku 0 2 1 1
lemma qah : ∀ a b c d:O,
  let f:=ku a b c d
  (Finset.univ.image f).card<=2\/
  ∃ g:Bool×Bool×Bool,kt g f=qed\/kt g f=qee\/kt g f=qdx\/kt g f=qef\/kt g f=qeg:=by
 decide
lemma qbe (f:I×I->O) : (Finset.univ.image f).card<=2\/ ∃ g:Bool×Bool×Bool, kt g f=qed\/kt g f=qee\/kt g f=qdx\/ kt g f=qef\/kt g f=qeg:=by
 have a:f=ku (f (0,0)) (f (0,1)) (f (1,0)) (f (1,1)):=by
  funext ⟨u,v⟩;fin_cases u <;> fin_cases v <;> rfl
 rw [a];exact qah (f (0,0)) (f (0,1)) (f (1,0)) (f (1,1))
lemma qak {U V X Y Z:Type*} [FT U] [FT V] [FT X] [FT Y] [FT Z] (KY:X->Y->G) (KZ:X->Z->G) (a:X->G) (eU:U ≃ U) (eV:V ≃ V) (R:U×V×X->G) : qo KY KZ a (fun t=>R (eU t.1,eV t.2.1,t.2.2))=qo KY KZ a R:=by
 let b:U×V×X->G:=fun t=>R (eU t.1,eV t.2.1,t.2.2)
 let i:(U×V×X) ≃ (U×V×X):=
  { toFun:=fun t=>(eU t.1,eV t.2.1,t.2.2)
    invFun:=fun t=>(eU.symm t.1,eV.symm t.2.1,t.2.2)
    left_inv:=fun ⟨u,v,x⟩=> by simp
    right_inv:=fun ⟨u,v,x⟩=> by simp }
 have r:push (fun t:U×V×X=>t.2.2) b=push (fun t:U×V×X=>t.2.2) R:=by
  funext x;simp only [push,b];exact _fse i _ _ (fun ⟨_,_,_⟩=> by simp [i])
 have j:o (push (fun t:U×V×X=>(t.1,t.2.1)) b) = o (push (fun t:U×V×X=>(t.1,t.2.1)) R):=by
  have:push (fun t:U×V×X=>(t.1,t.2.1)) R = push (Equiv.prodCongr eU eV) (push (fun t:U×V×X=>(t.1,t.2.1)) b):=by
    funext ⟨u,v⟩;rw [T];simp only [push,b]
    exact (_fse i _ _ (fun ⟨u',v',x'⟩=> by
     simp only [i,Equiv.coe_fn_mk,Function.comp_apply,Equiv.prodCongr_apply,Prod.map_apply]
     by_cases h:(eU u',eV v')=(u,v) <;> simp [h])).symm
  rw [this,qa]
 have k:o (qc KY (push (fun t:U×V×X=>(t.1,t.2.2)) b)) = o (qc KY (push (fun t:U×V×X=>(t.1,t.2.2)) R)):=by
  have:qc KY (push (fun t:U×V×X=>(t.1,t.2.2)) R) = push (Equiv.prodCongr eU (Equiv.refl Y)) (qc KY (push (fun t:U×V×X=>(t.1,t.2.2)) b)):=by
    funext ⟨u,y⟩;rw [zb];simp only [Equiv.prodCongr_symm,Equiv.prodCongr_apply,Equiv.refl_symm,Equiv.refl_apply,Prod.map_apply,qc]
    refine _sr (fun x _=>?_);congr 1
    simp only [push,b]
    exact (_fse i _ _ (fun ⟨u',v',x'⟩=> by
     simp only [i,Equiv.coe_fn_mk]
     have e:(u',x')=(eU.symm u,x)↔(eU u',x')=(u,x):=by
      simp only [Prod.mk.injEq,← Equiv.eq_symm_apply eU]
     by_cases h:(eU u',x')=(u,x) <;> simp [e,h])).symm
  rw [this,qa]
 have q:o (qc KZ (push (fun t:U×V×X=>(t.2.1,t.2.2)) b)) = o (qc KZ (push (fun t:U×V×X=>(t.2.1,t.2.2)) R)):=by
  have:qc KZ (push (fun t:U×V×X=>(t.2.1,t.2.2)) R) = push (Equiv.prodCongr eV (Equiv.refl Z)) (qc KZ (push (fun t:U×V×X=>(t.2.1,t.2.2)) b)):=by
    funext ⟨v,z⟩;rw [zb];simp only [Equiv.prodCongr_symm,Equiv.prodCongr_apply,Equiv.refl_symm,Equiv.refl_apply,Prod.map_apply,qc]
    refine _sr (fun x _=>?_);congr 1
    simp only [push,b]
    exact (_fse i _ _ (fun ⟨u',v',x'⟩=> by
     simp only [i,Equiv.coe_fn_mk]
     have e:(v',x')=(eV.symm v,x)↔(eV v',x')=(v,x):=by
      simp only [Prod.mk.injEq,← Equiv.eq_symm_apply eV]
     by_cases h:(eV v',x')=(v,x) <;> simp [e,h])).symm
  rw [this,qa]
 dsimp [qo];rw [r,j,k,q]
lemma vt {U V Y:Type*} [FT U] [FT V] [FT Y] {KY KZ:O->Y->G} {a:O->G} (i:∀ x y,KZ x y=KY (qu x) y) (k:∀ x,a (qu x)=a x) (R:U×V×O->G) : qo KY KZ a (fun t:V×U×O=>R (t.2.1,t.1,qu t.2.2))=qo KY KZ a R:=by
 let Q:U×V×O->G:=fun t=>R (t.1,t.2.1,qu t.2.2)
 have r:qo KY KZ a (fun t:V×U×O=>R (t.2.1,t.1,qu t.2.2))=qo KZ KY a Q:= xq KZ KY a Q;rw [r];have j:∀ x y,KY x y=KZ (qu x) y:=fun x y=> by rw [i,q9]
 have q:∀ x,push (fun t:U×V×O=>t.2.2) Q x = push (fun t:U×V×O=>t.2.2) R (qu x):=by
  intro x;simp only [push,Q]
  let e:(U×V×O) ≃ (U×V×O):=
    { toFun:=fun t=>(t.1,t.2.1,qu t.2.2)
      invFun:=fun t=>(t.1,t.2.1,qu t.2.2)
      left_inv:=fun ⟨u,v,z⟩=> by simp [q9]
      right_inv:=fun ⟨u,v,z⟩=> by simp [q9] }
  exact _fse e _ _ (fun ⟨u,v,z⟩=> by
    simp only [e,Equiv.coe_fn_mk];have b:z=x↔qu z=qu x:=qu.injective.eq_iff.symm
    by_cases hz:z=x
    · rw [if_pos hz,if_pos (b.mp hz)]
    · rw [if_neg hz,if_neg (mt b.mpr hz)])
 have hY:qb KZ (push (fun t:U×V×O=>t.2.2) Q) = qb KY (push (fun t:U×V×O=>t.2.2) R):=by
  funext y;simp only [qb,q,i];exact _fse qu _ _ (fun _=>rfl)
 have hZ:qb KY (push (fun t:U×V×O=>t.2.2) Q) = qb KZ (push (fun t:U×V×O=>t.2.2) R):=by
  funext y;simp only [qb,q,j];exact _fse qu _ _ (fun _=>rfl)
 have h0:push (fun t:U×V×O=>(t.1,t.2.1)) Q = push (fun t:U×V×O=>(t.1,t.2.1)) R:=by
  funext uv;simp only [push,Q]
  let e:(U×V×O) ≃ (U×V×O):=
    { toFun:=fun t=>(t.1,t.2.1,qu t.2.2)
      invFun:=fun t=>(t.1,t.2.1,qu t.2.2)
      left_inv:=fun ⟨u,v,z⟩=> by simp [q9]
      right_inv:=fun ⟨u,v,z⟩=> by simp [q9] }
  exact _fse e _ _ (fun _=>rfl)
 have h1:qc KZ (push (fun t:U×V×O=>(t.1,t.2.2)) Q) = qc KY (push (fun t:U×V×O=>(t.1,t.2.2)) R):=by
  funext ⟨u,y⟩;simp only [qc,i]
  have h2:∀ x,push (fun t:U×V×O=>(t.1,t.2.2)) Q (u,x) = push (fun t:U×V×O=>(t.1,t.2.2)) R (u,qu x):=by
    intro x;simp only [push,Q]
    let e:(U×V×O) ≃ (U×V×O):=
      { toFun:=fun t=>(t.1,t.2.1,qu t.2.2)
        invFun:=fun t=>(t.1,t.2.1,qu t.2.2)
        left_inv:=fun ⟨u',v',z⟩=> by simp [q9]
        right_inv:=fun ⟨u',v',z⟩=> by simp [q9] }
    exact _fse e _ _ (fun ⟨u',v',z⟩=> by
      simp only [e,Equiv.coe_fn_mk]
      have b:(u',z)=(u,x)↔(u',qu z)=(u,qu x):=by
        simp only [Prod.mk.injEq,qu.injective.eq_iff]
      by_cases h:(u',z)=(u,x)
      · rw [if_pos h,if_pos (b.mp h)]
      · rw [if_neg h,if_neg (mt b.mpr h)])
  simp_rw [h2];exact _fse qu _ _ (fun _=>rfl)
 have h3:qc KY (push (fun t:U×V×O=>(t.2.1,t.2.2)) Q) = qc KZ (push (fun t:U×V×O=>(t.2.1,t.2.2)) R):=by
  funext ⟨v,y⟩;simp only [qc,j]
  have h4:∀ x,push (fun t:U×V×O=>(t.2.1,t.2.2)) Q (v,x) = push (fun t:U×V×O=>(t.2.1,t.2.2)) R (v,qu x):=by
    intro x;simp only [push,Q]
    let e:(U×V×O) ≃ (U×V×O):=
      { toFun:=fun t=>(t.1,t.2.1,qu t.2.2)
        invFun:=fun t=>(t.1,t.2.1,qu t.2.2)
        left_inv:=fun ⟨u',v',z⟩=> by simp [q9]
        right_inv:=fun ⟨u',v',z⟩=> by simp [q9] }
    exact _fse e _ _ (fun ⟨u',v',z⟩=> by
      simp only [e,Equiv.coe_fn_mk]
      have b:(v',z)=(v,x)↔(v',qu z)=(v,qu x):=by
        simp only [Prod.mk.injEq,qu.injective.eq_iff]
      by_cases h:(v',z)=(v,x)
      · rw [if_pos h,if_pos (b.mp h)]
      · rw [if_neg h,if_neg (mt b.mpr h)])
  simp_rw [h4];exact _fse qu _ _ (fun _=>rfl)
 have ha:∑ x:O,push (fun t:U×V×O=>t.2.2) Q x*a x = ∑ x:O,push (fun t:U×V×O=>t.2.2) R x*a x:=by
  simp_rw [q]
  trans ∑ x:O,push (fun t:U×V×O=>t.2.2) R (qu x)*a (qu x)
  · refine _sr (fun x _=> by rw [k x])
  · exact _fse qu _ _ (fun _=>rfl)
 dsimp [qo];rw [hY,hZ,h0,h1,h3,ha]
lemma qcn {Y:Type*} [FT Y] {KY KZ:O->Y->G} {a:O->G} (b:∀ x y,KZ x y=KY (qu x) y) (h:∀ x,a (qu x)=a x) (p:O->G) : qbd KZ KY a p=qbd KY KZ a (fun x=>p (qu x)):=by
 have e:∀ x y,KY x y=KZ (qu x) y:=fun x y=> by rw [b,q9]
 have j:qb KZ p=qb KY (fun x=>p (qu x)):=by
  funext y;simp only [qb]
  symm;exact _fse qu _ _ (fun x=> by rw [b,q9])
 have k:qb KY p=qb KZ (fun x=>p (qu x)):=by
  funext y;simp only [qb]
  symm;exact _fse qu _ _ (fun x=> by rw [e,q9])
 have q:∑ x:O,p x*(a x-o (KZ x)) = ∑ x:O,p (qu x)*(a x-o (KY x)):=by
  symm;refine _fse qu _ _ (fun x=>?_)
  have i:KZ (qu x)=KY x:=funext (fun y=> by rw [b,q9])
  rw [h x,i]
 dsimp [qbd];rw [j,k,q]
lemma je {Y:Type*} [FT Y] {KY KZ:O->Y->G} {a:O->G} (e:∀ x y,KZ x y=KY (qu x) y) (i:∀ x,a (qu x)=a x) (g:Bool×Bool×Bool) {p:I×I->G} (hp:qf p) (f:I×I->O) : qf (ki g p)/\ qo KY KZ a (q4 (ki g p) (kt g f))=qo KY KZ a (q4 p f):=by
 let j:I ≃ I:=if g.1 then qbw else Equiv.refl _
 let k:I ≃ I:=if g.2.1 then qbw else Equiv.refl _
 have q:qf (ki g p):=by
  refine ⟨fun uv=> by dsimp [ki];split_ifs <;> exact hp.1 _,?_⟩
  let e2:(I×I) ≃ (I×I):=
   if g.2.2 then (Equiv.prodCongr j k).trans (_epc _ _)
   else Equiv.prodCongr j k
  have r:∀ uv,ki g p uv=p (e2 uv):=fun ⟨u,v⟩=> by
   rcases g with ⟨su,sv,s12⟩
   cases su <;> cases sv <;> cases s12 <;> rfl
  simp_rw [r];exact (_fse e2 _ _ (fun _=>rfl)).trans hp.2
 refine ⟨q,?_⟩
 rcases g with ⟨su,sv,s12⟩
 cases s12
 ·
  have b:q4 (ki (su,sv,false) p) (kt (su,sv,false) f) = fun t=>q4 p f (j t.1,k t.2.1,t.2.2):=by
   funext ⟨u,v,x⟩;cases su <;> cases sv <;> rfl
  rw [b];exact qak KY KZ a j k (q4 p f)
 ·
  have b:q4 (ki (su,sv,true) p) (kt (su,sv,true) f) = fun t=>(fun s:I×I×O=>q4 p f (s.2.1,s.1,qu s.2.2)) (j t.1,k t.2.1,t.2.2):=by
   funext ⟨u,v,x⟩;dsimp [q4,ki,kt,j,k]
   have z:∀ y:O,qu y=x↔y=qu x:=fun y=>
    ⟨fun h=> by rw [← h,q9],fun h=> by rw [h,q9]⟩
   cases su <;> cases sv <;> simp [z]
  rw [b];have h1:=qak KY KZ a j k (fun s:I×I×O=>q4 p f (s.2.1,s.1,qu s.2.2));rw [h1,vt e i]
theorem jr {Y:Type*} [FT Y] {KY KZ:O->Y->G} {a:O->G} {c_lo c_hi D_max S_sup δ_marg B_0:G} (h6:0<c_lo) (h8:∀ x y,c_lo<=KY x y) (g3:∀ x y,KY x y<=c_hi) (b:∀ x,∑ y:Y,KY x y=1) (i:∀ x y,KZ x y=KY (qu x) y) (k:∀ x,a (qu x)=a x) (g4:log (c_hi/c_lo)<=D_max) (e5:S_sup + δ_marg*D_max<=B_0) (hδ_nn:0<=δ_marg) (v0:∀ p:O->G,qf p->qbd KY KZ a p<=S_sup) (u6:∀ p:I×I->G,qf p-> δ_marg<=p (0,0)+p (0,1)->δ_marg<=p (1,0)+p (1,1)-> δ_marg<=p (0,0)+p (1,0)->δ_marg<=p (0,1)+p (1,1)-> qo KY KZ a (q4 p qed)<=B_0) (u7:∀ p:I×I->G,qf p-> δ_marg<=p (0,0)+p (0,1)->δ_marg<=p (1,0)+p (1,1)-> δ_marg<=p (0,0)+p (1,0)->δ_marg<=p (0,1)+p (1,1)-> qo KY KZ a (q4 p qee)<=B_0) (k3:∀ p:I×I->G,qf p-> δ_marg<=p (0,0)+p (0,1)->δ_marg<=p (1,0)+p (1,1)-> δ_marg<=p (0,0)+p (1,0)->δ_marg<=p (0,1)+p (1,1)-> p (1,0)<=p (0,1)-> qo KY KZ a (q4 p qdx)<=B_0) (u8:∀ p:I×I->G,qf p-> δ_marg<=p (0,0)+p (0,1)->δ_marg<=p (1,0)+p (1,1)-> δ_marg<=p (0,0)+p (1,0)->δ_marg<=p (0,1)+p (1,1)-> qo KY KZ a (q4 p qef)<=B_0) (u9:∀ p:I×I->G,qf p-> δ_marg<=p (0,0)+p (0,1)->δ_marg<=p (1,0)+p (1,1)-> δ_marg<=p (0,0)+p (1,0)->δ_marg<=p (0,1)+p (1,1)-> qo KY KZ a (q4 p qeg)<=B_0) : ∀ (kU kV:ℕ) (R:Fin kU×Fin kV×O->G),qf R->qo KY KZ a R<=B_0:=by
 have r:∀ x y,0<=KY x y:=fun x y=>_lt (_lo h6) (h8 x y);have h5:∀ x y,0<=KZ x y:=fun x y=> by rw [i];exact r _ _
 have z:∀ x,∑ y:Y,KZ x y=1:=fun x=> by simp_rw [i];exact b _
 have g0:S_sup<=B_0:=by
   have u0:0<=D_max:=by
     have u1:Nonempty Y:=by
       by_contra hemp;rw [not_nonempty_iff] at hemp
       have:∑ y:Y,KY 0 y=0:=_sz (fun y _=>isEmptyElim y);linarith [b 0]
     obtain ⟨y₀⟩:=u1;have e3:c_lo<=c_hi:=_lt (h8 0 y₀) (g3 0 y₀);exact _lt (Real.log_nonneg ((one_le_div h6).mpr e3)) g4
   nlinarith
 have g5:∀ p:O->G,qf p->qbd KZ KY a p<=S_sup:=by
   intro p hp;rw [qcn i k]
   refine v0 _ ⟨fun x=>hp.1 _,?_⟩
   exact (_fse qu _ _ (fun _=>rfl)).trans hp.2
 have g1:∀ {kU' kV':ℕ} (R':Fin kU'×Fin kV'×O->G),qf R' -> (kU'=1\/kV'=1)->qo KY KZ a R' <= B_0:=by
   intro kU' kV' R' hR' h1;rcases h1 with rfl | rfl
   · have:=j4 r b h5 z a hR';exact _lt this (_lt (g5 _ (qk hR')) g0)
   · let u2:Fin 1×Fin kU'×O->G:=fun t=>R' (t.2.1,t.1,qu t.2.2)
     have g2:qf u2:=by
       refine ⟨fun t=>hR'.1 _,?_⟩
       let e:(Fin 1×Fin kU'×O) ≃ (Fin kU'×Fin 1×O):=
         { toFun:=fun t=>(t.2.1,t.1,qu t.2.2)
           invFun:=fun t=>(t.2.1,t.1,qu t.2.2)
           left_inv:=fun ⟨_,_,x⟩=> by simp [q9]
           right_inv:=fun ⟨_,_,x⟩=> by simp [q9] }
       exact (_fse e u2 R' (fun _=>rfl)).trans hR'.2
     have h9:=vt i k R';rw [← h9];have:=j4 r b h5 z a g2;exact _lt this (_lt (g5 _ (qk g2)) g0)
 have g6:∀ (p:I×I->G) (hp:qf p) (f:I×I->O),(p (0,0)+p (0,1) < δ_marg\/p (1,0)+p (1,1) < δ_marg\/p (0,0)+p (1,0) < δ_marg\/p (0,1)+p (1,1) < δ_marg)-> qo KY KZ a (q4 p f)<=B_0:=by
   have h7:∀ (q:I×I->G) (hq:qf q) (h:I×I->O),q (0,0)+q (0,1) < δ_marg->qo KY KZ a (q4 q h)<=B_0:=by
     intro q hq h hlt;have j:qf (q4 q h):=qaz hq h;have h1:=kw r b h5 z a j;have h2:=v5 h6 h8 g3 b j;have h3:=g5 _ (qk (f:=fun t:I×I×O=>t.2.2) j)
     have v1:push (fun t:I×I×O=>t.1) (q4 q h) 0=q (0,0)+q (0,1):=by
       simp only [push,q4,_sp,_f2];simp
     rw [v1] at h2;have u3:0<=q (0,0)+q (0,1):=_an (hq.1 _) (hq.1 _)
     have u0:0<=D_max:=by
       have u1:Nonempty Y:=by
         by_contra hemp;rw [not_nonempty_iff] at hemp
         have:∑ y:Y,KY 0 y=0:=_sz (fun y _=>isEmptyElim y);linarith [b 0]
       obtain ⟨y₀⟩:=u1;exact _lt (Real.log_nonneg ((one_le_div h6).mpr (_lt (h8 0 y₀) (g3 0 y₀)))) g4
     have h4:(q (0,0)+q (0,1))*log (c_hi/c_lo)<=δ_marg*D_max:=by
       calc
         ((q (0,0)+q (0,1))*log (c_hi/c_lo)) ≤ (q (0,0)+q (0,1))*D_max:=_ml g4 u3
         _<=δ_marg*D_max:=_mr (_lo hlt) u0
     linarith
   intro p hp f hlt;rcases hlt with h0 | h1 | h2 | h3
   · exact h7 p hp f h0
   · obtain ⟨hp',h9⟩:=je i k (true,false,false) hp f;rw [← h9];exact h7 _ hp' _ (by simpa [ki,qbw] using h1)
   · obtain ⟨hp',h9⟩:=je i k (false,false,true) hp f;rw [← h9];exact h7 _ hp' _ (by simpa [ki] using h2)
   · obtain ⟨hp',h9⟩:=je i k (true,false,true) hp f;rw [← h9];exact h7 _ hp' _ (by simpa [ki,qbw] using h3)
 intro kU kV R hR;obtain ⟨kU',kV',R',hkU',hkV',hsum',hR',_,u5⟩:= k7 r b h5 z a Finset.univ (kU+kV) kU kV le_rfl R hR (fun _ _ x hx=>_ab (_mu x) hx);have u4:(Finset.univ:Finset (O)).card=3:=(by decide);rw [u4] at hsum'
 by_cases hdeg:kU'=1\/kV'=1
 · exact _lt u5 (g1 R' hR' hdeg)
 · have v2:kU'=2:=(by omega);have v3:kV'=2:=(by omega);subst v2;subst v3
   obtain ⟨p,f,hp,_,e0⟩:=qbb r h5 a Finset.univ hR' (fun _ _ x hx=>_ab (_mu x) hx)
   refine _lt u5 (_lt e0 ?_)
   rcases qbe f with hcard2 | ⟨g,hg⟩
   ·
     have j:qf (q4 p f):=qaz hp f
     have g7:∀ u v x,x ∉ Finset.univ.image f->q4 p f (u,v,x)=0:=by
       intro u v x hx;dsimp [q4];rw [if_neg];intro h9;subst h9;exact hx (Finset.mem_image_of_mem f (_mu (u,v)))
     obtain ⟨kU'',kV'',u2,hkU'',hkV'',hsum'',hR'',_,e1⟩:= k7 r b h5 z a (Finset.univ.image f) 4 2 2 le_rfl (q4 p f) j g7;have e4:kU''=1\/kV''=1:=(by omega);exact _lt e1 (g1 u2 hR'' e4)
   ·
     obtain ⟨hp',h9⟩:=je i k g hp f;rw [← h9]
     let p':=ki g p
     by_cases hsmall : p' (0,0)+p' (0,1) < δ_marg\/p' (1,0)+p' (1,1) < δ_marg\/p' (0,0)+p' (1,0) < δ_marg\/p' (0,1)+p' (1,1) < δ_marg
     · exact g6 p' hp' (kt g f) hsmall
     · push Not at hsmall
       obtain ⟨g9,k0,k1,k2⟩:=hsmall;rcases hg with h0 | h1 | h2 | h3 | h4
       · rw [h0];exact u6 p' hp' g9 k0 k1 k2
       · rw [h1];exact u7 p' hp' g9 k0 k1 k2
       · rw [h2]
         by_cases hord:p' (1,0)<=p' (0,1)
         · exact k3 p' hp' g9 k0 k1 k2 hord
         · push Not at hord
           obtain ⟨hp'',e2⟩:=je i k (false,false,true) hp' qdx
           have g8:kt (false,false,true) qdx=qdx:=by
             funext ⟨u,v⟩;fin_cases u <;> fin_cases v <;> rfl
           rw [← e2,g8]
           refine k3 _ hp'' ?_ ?_ ?_ ?_ ?_
           · dsimp only [ki,↓reduceIte];exact k1
           · dsimp only [ki,↓reduceIte];exact k2
           · dsimp only [ki,↓reduceIte];exact g9
           · dsimp only [ki,↓reduceIte];exact k0
           · dsimp only [ki,↓reduceIte];exact _lo hord
       · rw [h3];exact u8 p' hp' g9 k0 k1 k2
       · rw [h4];exact u9 p' hp' g9 k0 k1 k2
noncomputable def zn (p:G):G:= negMulLog p+negMulLog (1-p)
noncomputable def kc {X Y Z:Type*} [FT X] [FT Y] [FT Z] (KY:X->Y->G) (KZ:X->Z->G) (a:X->G) (B0:G) (p:X->G):G:= (1/2:G)*o (qb KY p)+(1/2:G)*o (qb KZ p) -(∑ x:X,p x*a x)+B0
lemma js {α:Type*} [FT α] {c:G} (_hc:0<=c) {p:α -> G} (_hp:∀ a,0<=p a) : o (fun a=>c*p a)=c*o p+(∑ a:α,p a)*negMulLog c:=by
 dsimp [o];rw [_ms,_sm,← _sa]
 refine _sr (fun a _=>?_)
 dsimp [negMulLog]
 by_cases hc0:c=0
 · simp [hc0]
 · by_cases hp0:p a=0
   · simp [hp0]
   · rw [_lm hc0 hp0];ring
lemma jt {A B₁ B₂:Type*} [FT A] [FT B₁] [FT B₂] {b:G} (e:0<=b) (j:b<=1) {q₀:A×B₁ -> G} (h:qf q₀) {q₁:A×B₂ -> G} (i:qf q₁) :
   let q:A×(B₁ ⊕ B₂)->G:=fun ab=>
    match ab.2 with
    | Sum.inl b₁=>b*q₀ (ab.1,b₁)
    | Sum.inr b₂=>(1-b)*q₁ (ab.1,b₂)
   o q=zn b+b*o q₀ + (1-b)*o q₁:=by
 intro q
 dsimp [o]
 rw [_sp]
 trans (∑ a:A,∑ b₁:B₁,negMulLog (b*q₀ (a,b₁))) +(∑ a:A,∑ b₂:B₂,negMulLog ((1-b)*q₁ (a,b₂)))
 · rw [← _sa]
   refine _sr (fun a _=>Fintype.sum_sum_type _)
 · have k:(∑ a:A,∑ b₁:B₁,negMulLog (b*q₀ (a,b₁)))=o (fun x=>b*q₀ x):=by
    dsimp [o];rw [_sp]
   have r:(∑ a:A,∑ b₂:B₂,negMulLog ((1-b)*q₁ (a,b₂)))=o (fun x=>(1-b)*q₁ x):=by
    dsimp [o];rw [_sp]
   rw [k,r,js e h.1,js (by linarith) i.1,h.2,i.2,_om,_om]
   dsimp [zn,o];ring
lemma ju {α:Type*} [FT α] [Nonempty α] {p:α -> G} (hp:qf p) : o p<=log (Fintype.card α:G):=by
 have b:(0:G)<(Fintype.card α:G):=Nat.cast_pos.mpr Fintype.card_pos
 let u:α -> G:=fun _=>(1:G)/(Fintype.card α:G)
 have e:∀ a,0<u a:=fun _=>_dp one_pos b
 have h:∑ a:α,u a=1:=by
  simp [u,_sct,nsmul_eq_mul]
 have k:0<=klN p u:=xo hp.1 (fun a=>_lo (e a)) (fun a ha=>_ab ha (_ng (e a))) (by rw [hp.2,h])
 have j:klN p u=- o p+log (Fintype.card α:G):=by
  dsimp [klN,o,negMulLog,u]
  trans ∑ a:α,(p a*log (p a)+p a*log (Fintype.card α:G))
  · refine _sr (fun a _=>?_)
    by_cases hpa:p a=0
    · simp [hpa]
    · have i:p a/(1/(Fintype.card α:G))=p a*(Fintype.card α:G):=by
       field_simp [_ng b]
      rw [if_neg hpa,i,_lm hpa (_ng b)];ring
  · rw [_sa,← _sm,hp.2,_om,← _sng];congr 1;refine _sr (fun a _=> by ring)
 linarith
def g0 (N:ℕ):O×Fin N->Fin (N+1)
 | (0,k)=>k.succ
 | (1,_)=>0
 | (2,_)=>0
lemma qdq {N:ℕ} (hN:1<=N) {p:O×Fin N->G} (hp:qf p) :
   let p0:G:=push Prod.fst p 0
   o (push (g0 N) p)<=zn p0+p0*log (N:G):=by
 classical
 intro p0
 have:Nonempty (Fin N):=⟨⟨0,hN⟩⟩
 let q:=push (g0 N) p
 have a:∑ k:Fin N,q k.succ=p0:=by
   have hk:∀ k:Fin N,q k.succ=p (0,k):=by
    intro k;simp only [q,push,_sp];rw [_f3]
    trans (∑ y:Fin N,if g0 N (0,y)=k.succ then p (0,y) else 0)+0+0
    · congr 1
      · congr 1
        · exact _sr (fun _ _=> by split_ifs <;> rfl)
        · exact _sz (fun j _=> by
           have i:g0 N (1,j)≠k.succ:=(Fin.succ_ne_zero k).symm;rw [if_neg i])
      · exact _sz (fun j _=> by
          have i:g0 N (2,j)≠k.succ:=(Fin.succ_ne_zero k).symm;rw [if_neg i])
    · rw [_az,_az];rw [_ss k]
      · simp [g0]
      · intro j _ i;simp [g0,Fin.succ_inj,i]
      · exact _nu
   simp_rw [hk]
   simp only [p0,push,_sp]
   rw [_f3]
   simp
 have h1:q 0=1-p0:=by
   have h2:q 0 + ∑ k:Fin N,q k.succ=1:=by
    have:=wd (g0 N) p;rw [hp.2,Fin.sum_univ_succ] at this;exact this
   linarith
 have b:0<=p0:=qe hp.1 0
 have h:∀ s,0<=q s:=qe hp.1
 change o q<=zn p0+p0*log (N:G)
 dsimp [o]
 rw [Fin.sum_univ_succ,h1]
 dsimp [zn]
 by_cases hp0:p0=0
 · have v:∀ k:Fin N,q k.succ=0:=fun k=>_la (by
    have:=Finset.single_le_sum (f:=fun j:Fin N=>q j.succ) (fun _ _=>h _) (_mu k);linarith) (h _)
   simp [hp0,v]
 · have t:0<p0:=_lln b (Ne.symm hp0)
   let r:Fin N->G:=fun k=>q k.succ/p0
   have e:qf r:=⟨fun k=>_dn (h _) (_lo t),by dsimp [r];rw [← _sd,a,_ds hp0]⟩
   have x:(fun k:Fin N=>q k.succ)=fun k=>p0*r k:=by
    funext k;dsimp [r];field_simp [hp0]
   have h0:∑ k:Fin N,negMulLog (q k.succ)=p0*o r+negMulLog p0:=by
    change o (fun k:Fin N=>q k.succ)=_
    rw [x,js b e.1,e.2,_om]
   have z:=ju e
   rw [_cf] at z
   have:=_ml z b
   linarith
noncomputable def qp {X S:Type*} [FT S] (g:X->S):X->S×S->G:= open Classical in fun x ss=> if ss=(g x,g x) then 1 else 0
lemma wj {X S:Type*} [FT S] (g:X->S):IsBC (qp g):=by
 classical
 refine ⟨fun x ss=> by dsimp [qp];split_ifs <;> norm_num,fun x=>?_⟩
 dsimp [qp];rw [Finset.sum_ite_eq'];simp
lemma j8 {kQ kU kV:ℕ} {X S:Type*} [FT X] [FT S] (g:X->S) {P:Fin kQ×Fin kU×Fin kV×X->G} (hP:qf P) : q8 (qp g) P<= o (push (fun t:Fin kQ×Fin kU×Fin kV×X=>g t.2.2.2) P):=by
 classical
 have h5:∀ R:Fin kU×Fin kV×X->G,qf R-> qo (fun x s=> ∑ s':S,qp g x (s,s')) (fun x s=> ∑ s':S,qp g x (s',s)) (fun _=>0) R<=0:=by
  intro R hR
  have h6:∀ x s,(∑ s':S,qp g x (s,s'))=if g x=s then 1 else 0:=by
    intro x s;dsimp [qp]
    by_cases h:g x=s
    · rw [if_pos h,_ss (g x)]
      · simp [h]
      · intro s' _ a;have:(s,s')≠(g x,g x):=fun heq=>a (Prod.mk.inj heq).2;simp [this]
      · exact _nu
    · rw [if_neg h];refine _sz (fun s' _=>?_)
      have:(s,s')≠(g x,g x):=fun heq=>h (Prod.mk.inj heq).1.symm;simp [this]
  have h7:∀ x s,(∑ s':S,qp g x (s',s))=if g x=s then 1 else 0:=by
    intro x s;dsimp [qp]
    by_cases h:g x=s
    · rw [if_pos h,_ss (g x)]
      · simp [h]
      · intro s' _ a;have:(s',s)≠(g x,g x):=fun heq=>a (Prod.mk.inj heq).1;simp [this]
      · exact _nu
    · rw [if_neg h];refine _sz (fun s' _=>?_)
      have:(s',s)≠(g x,g x):=fun heq=>h (Prod.mk.inj heq).2.symm;simp [this]
  let b:Fin kU×Fin kV×S->G:=push (fun t:Fin kU×Fin kV×X=>(t.1,t.2.1,g t.2.2)) R
  have q:qf b:=qk hR;have h0:=ww q.1
  let i:S×(Fin kU×Fin kV)->G:=push (fun t:Fin kU×Fin kV×X=>(g t.2.2,(t.1,t.2.1))) R
  have r:o i=o b:=by
    let e:(Fin kU×Fin kV×S) ≃ (S×(Fin kU×Fin kV)):=
      { toFun:=fun t=>(t.2.2,(t.1,t.2.1))
        invFun:=fun t=>(t.2.1,t.2.2,t.1)
        left_inv:=fun _=>rfl
        right_inv:=fun _=>rfl }
    have:i=push e b:=(by dsimp [i,b];rw [T];rfl);rw [this,qa]
  have y:=zf (p:=i) (qe hR.1)
  have z:o (push (fun t:Fin kU×Fin kV×X=>(t.1,t.2.1)) R)<=o b:=by
    have hm:push Prod.snd i=push (fun t:Fin kU×Fin kV×X=>(t.1,t.2.1)) R:=by
      dsimp [i];rw [T];rfl
    rw [← r,y,hm]
    have g1:0<= ∑ uv:Fin kU×Fin kV,push (fun t:Fin kU×Fin kV×X=>(t.1,t.2.1)) R uv *o (fun s=>i (s,uv)/push (fun t:Fin kU×Fin kV×X=>(t.1,t.2.1)) R uv):=by
      refine _sn (fun uv _=>?_)
      by_cases huv:push (fun t:Fin kU×Fin kV×X=>(t.1,t.2.1)) R uv=0
      · simp [huv]
      · have j:0<push (fun t:Fin kU×Fin kV×X=>(t.1,t.2.1)) R uv:= _lln (qe hR.1 uv) (Ne.symm huv)
        refine _mn (_lo j) (qbv ⟨fun s=>_dn (qe hR.1 _) (_lo j),?_⟩)
        rw [← _sd]
        have k:∑ s:S,i (s,uv)=push (fun t:Fin kU×Fin kV×X=>(t.1,t.2.1)) R uv:=by
          rw [← hm];dsimp [push];rw [_sp]
          refine _sr (fun s _=> by
           symm;rw [_ss uv]
           · simp
           · intro uv' _ a;simp [a]
           · exact _nu)
        rw [k,_ds huv]
    linarith
  have hS:qb (fun x s=> if g x=s then 1 else 0) (push (fun t:Fin kU×Fin kV×X=>t.2.2) R) = push (fun t:Fin kU×Fin kV×S=>t.2.2) b:=by
    dsimp [b];rw [T];funext s;simp only [qb,push]
    trans ∑ x:X,∑ t:Fin kU×Fin kV×X,if t.2.2=x/\g x=s then R t else 0
    · refine _sr (fun x _=>?_)
      rw [_sm]
      refine _sr (fun t _=> by by_cases h1:t.2.2=x <;> by_cases h2:g x=s <;> simp [h1,h2])
    · rw [_cm]
      refine _sr (fun t _=>?_)
      rw [_ss t.2.2]
      · by_cases h:g t.2.2=s <;> simp [h]
      · intro x _ a;simp [Ne.symm a]
      · exact _nu
  have h8:qc (fun x s=> if g x=s then 1 else 0) (push (fun t:Fin kU×Fin kV×X=>(t.1,t.2.2)) R) = push (fun t:Fin kU×Fin kV×S=>(t.1,t.2.2)) b:=by
    dsimp [b];rw [T];funext ⟨u,s⟩;simp only [qc,push]
    trans ∑ x:X,∑ t:Fin kU×Fin kV×X,if (t.1,t.2.2)=(u,x)/\g x=s then R t else 0
    · refine _sr (fun x _=>?_)
      rw [_sm]
      refine _sr (fun t _=> by by_cases h1:(t.1,t.2.2)=(u,x) <;> by_cases h2:g x=s <;> simp [h1,h2])
    · rw [_cm]
      refine _sr (fun t _=>?_)
      rw [_ss t.2.2]
      · by_cases hu:t.1=u <;> by_cases hs:g t.2.2=s <;> simp [hu,hs]
      · intro x _ a;have:(t.1,t.2.2)≠(u,x):=fun heq=>a (Prod.mk.inj heq).2.symm;simp [this]
      · exact _nu
  have h9:qc (fun x s=> if g x=s then 1 else 0) (push (fun t:Fin kU×Fin kV×X=>(t.2.1,t.2.2)) R) = push (fun t:Fin kU×Fin kV×S=>(t.2.1,t.2.2)) b:=by
    dsimp [b];rw [T];funext ⟨v,s⟩;simp only [qc,push]
    trans ∑ x:X,∑ t:Fin kU×Fin kV×X,if (t.2.1,t.2.2)=(v,x)/\g x=s then R t else 0
    · refine _sr (fun x _=>?_)
      rw [_sm]
      refine _sr (fun t _=> by by_cases h1:(t.2.1,t.2.2)=(v,x) <;> by_cases h2:g x=s <;> simp [h1,h2])
    · rw [_cm]
      refine _sr (fun t _=>?_)
      rw [_ss t.2.2]
      · by_cases hv:t.2.1=v <;> by_cases hs:g t.2.2=s
        · simp [hv,hs]
        · simp [hv,hs]
        · have a:t.2≠(v,t.2.2):=fun heq=>hv (congrArg Prod.fst heq);simp [hv,hs,a]
        · simp [hv,hs]
      · intro x _ a;have:(t.2.1,t.2.2)≠(v,x):=fun heq=>a (Prod.mk.inj heq).2.symm;simp [this]
      · exact _nu
  dsimp [qo]
  have h3:(fun x s=> ∑ s':S,qp g x (s,s'))=fun x s=> if g x=s then 1 else 0:=
    funext fun x=>funext fun s=>h6 x s
  have h4:(fun x s=> ∑ s':S,qp g x (s',s))=fun x s=> if g x=s then 1 else 0:=
    funext fun x=>funext fun s=>h7 x s
  rw [h3,h4,hS,h8,h9];dsimp [zl] at h0;simp only [mul_zero,_scz,_az];linarith
 have h:=wc (wj g) (fun _=>0) 0 h5 hP;simp only [mul_zero,_scz,sub_zero,_az] at h
 have hS:qb (fun x s=> ∑ s':S,qp g x (s,s')) (push (fun t:Fin kQ×Fin kU×Fin kV×X=>t.2.2.2) P) = push (fun t:Fin kQ×Fin kU×Fin kV×X=>g t.2.2.2) P:=by
  funext s;simp only [qb,push,qp]
  trans ∑ x:X,∑ t:Fin kQ×Fin kU×Fin kV×X,if t.2.2.2=x/\g x=s then P t else 0
  · refine _sr (fun x _=>?_)
    have k:(∑ s':S,if (s,s')=(g x,g x) then (1:G) else 0)=if g x=s then 1 else 0:=by
      by_cases h:g x=s
      · rw [if_pos h,_ss (g x)]
        · simp [h]
        · intro s' _ a;have:(s,s')≠(g x,g x):=fun heq=>a (Prod.mk.inj heq).2;simp [this]
        · exact _nu
      · rw [if_neg h];refine _sz (fun s' _=>?_)
        have:(s,s')≠(g x,g x):=fun heq=>h (Prod.mk.inj heq).1.symm;simp [this]
    rw [k,_sm]
    refine _sr (fun t _=> by by_cases h1:t.2.2.2=x <;> by_cases h2:g x=s <;> simp [h1,h2])
  · rw [_cm];refine _sr (fun t _=>?_)
    rw [_ss t.2.2.2]
    · by_cases h:g t.2.2.2=s <;> simp [h]
    · intro x _ a;simp [Ne.symm a]
    · exact _nu
 have g0:qb (fun x s=> ∑ s':S,qp g x (s',s)) (push (fun t:Fin kQ×Fin kU×Fin kV×X=>t.2.2.2) P) = push (fun t:Fin kQ×Fin kU×Fin kV×X=>g t.2.2.2) P:=by
  funext s;simp only [qb,push,qp]
  trans ∑ x:X,∑ t:Fin kQ×Fin kU×Fin kV×X,if t.2.2.2=x/\g x=s then P t else 0
  · refine _sr (fun x _=>?_)
    have k:(∑ s':S,if (s',s)=(g x,g x) then (1:G) else 0)=if g x=s then 1 else 0:=by
      by_cases h:g x=s
      · rw [if_pos h,_ss (g x)]
        · simp [h]
        · intro s' _ a;have:(s',s)≠(g x,g x):=fun heq=>a (Prod.mk.inj heq).1;simp [this]
        · exact _nu
      · rw [if_neg h];refine _sz (fun s' _=>?_)
        have:(s',s)≠(g x,g x):=fun heq=>h (Prod.mk.inj heq).2.symm;simp [this]
    rw [k,_sm]
    refine _sr (fun t _=> by by_cases h1:t.2.2.2=x <;> by_cases h2:g x=s <;> simp [h1,h2])
  · rw [_cm];refine _sr (fun t _=>?_)
    rw [_ss t.2.2.2]
    · by_cases h:g t.2.2.2=s <;> simp [h]
    · intro x _ a;simp [Ne.symm a]
    · exact _nu
 rw [hS,g0] at h;linarith
noncomputable def qz (W:O->O×O->G) (N:ℕ) (lam:G) : (O×Fin N)->(O ⊕ Fin (N+1))×(O ⊕ Fin (N+1))->G:= fun xk yz=>
 match yz with
 | (Sum.inl y,Sum.inl z)=>lam*W xk.1 (y,z)
 | (Sum.inr s₁,Sum.inr s₂)=>(1-lam)*qp (g0 N) xk (s₁,s₂)
 | _=>0
lemma vo {W:O->O×O->G} (hW:IsBC W) (N:ℕ) {a:G} (b:0<=a) (e:a<=1) : IsBC (qz W N a):=by
 refine ⟨fun xk yz=>?_,fun xk=>?_⟩
 · rcases yz with ⟨y | s₁,z | s₂⟩ <;> dsimp [qz]
   · exact _mn b (hW.1 xk.1 (y,z))
   · exact le_rfl
   · exact le_rfl
   · exact _mn (by linarith) ((wj (g0 N)).1 xk (s₁,s₂))
 · rw [_sp];rw [Fintype.sum_sum_type]
   have h:∑ y:O,∑ z:O ⊕ Fin (N+1),qz W N a xk (Sum.inl y,z)=a:=by
     trans ∑ y:O,∑ z:O,a*W xk.1 (y,z)
     · refine _sr (fun y _=>?_)
       rw [Fintype.sum_sum_type];simp [qz]
     · simp_rw [← _ms];rw [← _sp,hW.2 xk.1,_mo]
   have i:∑ s₁:Fin (N+1),∑ z:O ⊕ Fin (N+1),qz W N a xk (Sum.inr s₁,z)=1-a:=by
     trans ∑ s₁:Fin (N+1),∑ s₂:Fin (N+1),(1-a)*qp (g0 N) xk (s₁,s₂)
     · refine _sr (fun s₁ _=>?_)
       rw [Fintype.sum_sum_type];simp [qz]
     · simp_rw [← _ms];rw [← _sp,(wj (g0 N)).2 xk,_mo]
   rw [h,i];ring
lemma wf {kQ kU kV:ℕ} {X' Y' Z':Type*} [FT X'] [FT Y'] [FT Z'] {W':X' -> Y'×Z' -> G} (h5:IsBC W') (Q':Fin kQ×Fin kU×Fin kV×X' -> G) :
  let jj:(Fin kQ×Fin kU×Fin kV×X')×(Y'×Z')->G:=fun z=>Q' z.1*W' z.1.2.2.2 z.2
  q8 W' Q' = (1/2:G)*o (push (fun z=>(((),z.2.1):Unit×Y')) jj) +(1/2:G)*o (push (fun z=>(((),z.2.2):Unit×Z')) jj) +(1/2:G)*o (push (fun z=>(z.1.1,z.2.1)) jj) +(1/2:G)*o (push (fun z=>(z.1.1,z.2.2)) jj) +o (push (fun t:Fin kQ×Fin kU×Fin kV×X'=>(t.1,t.2.1,t.2.2.1)) Q') -o (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) jj) -o (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) jj):=by
 classical
 intro jj
 have a:∀ {A:Type} [FT A] (f:Fin kQ×Fin kU×Fin kV×X' -> A),push (fun z:(Fin kQ×Fin kU×Fin kV×X')×(Y'×Z')=>f z.1) jj=push f Q':=by
  intro A _ f;funext b;simp only [push,jj,_sp]
  refine _sr (fun q _=>_sr (fun u _=>
    _sr (fun v _=>_sr (fun x _=>?_))))
  split_ifs with h
  · simp_rw [← _ms];rw [← _sp,h5.2 x,_mo]
  · simp
 have i:push Prod.fst (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) jj) = push (fun t=>(t.1,t.2.1)) Q':=by rw [T];exact a (fun t=>(t.1,t.2.1))
 have j:push Prod.fst (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) jj) = push (fun t=>(t.1,t.2.2.1)) Q':=by rw [T];exact a (fun t=>(t.1,t.2.2.1))
 have k:o (push (fun t:Fin kU×Y'×Fin kQ=>(t.1,t.2.2)) (push (fun z=>(z.1.2.1,z.2.1,z.1.1)) jj))=o (push (fun t=>(t.1,t.2.1)) Q'):=by
  rw [T]
  change o (push (fun z=>(z.1.2.1,z.1.1)) jj)=_
  rw [a (fun t=>(t.2.1,t.1))]
  have:push (fun t:Fin kQ×Fin kU×Fin kV×X'=>(t.2.1,t.1)) Q' = push (_epc (Fin kQ) (Fin kU)) (push (fun t=>(t.1,t.2.1)) Q'):=by rw [T];rfl
  rw [this,qa]
 have r:o (push (fun t:Fin kV×Z'×Fin kQ=>(t.1,t.2.2)) (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) jj))=o (push (fun t=>(t.1,t.2.2.1)) Q'):=by
  rw [T]
  change o (push (fun z=>(z.1.2.2.1,z.1.1)) jj)=_
  rw [a (fun t=>(t.2.2.1,t.1))]
  have:push (fun t:Fin kQ×Fin kU×Fin kV×X'=>(t.2.2.1,t.1)) Q' = push (_epc (Fin kQ) (Fin kV)) (push (fun t=>(t.1,t.2.2.1)) Q'):=by rw [T];rfl
  rw [this,qa]
 have h0:o (push (fun t:Fin kU×Fin kV×Fin kQ=>(t.1,t.2.2)) (push (fun t=>(t.2.1,t.2.2.1,t.1)) Q'))=o (push (fun t=>(t.1,t.2.1)) Q'):=by
  rw [T]
  have:push (fun t:Fin kQ×Fin kU×Fin kV×X'=>(t.2.1,t.1)) Q' = push (_epc (Fin kQ) (Fin kU)) (push (fun t=>(t.1,t.2.1)) Q'):=by rw [T];rfl
  change o (push (fun t:Fin kQ×Fin kU×Fin kV×X'=>(t.2.1,t.1)) Q')=_
  rw [this,qa]
 have h1:o (push (fun t:Fin kU×Fin kV×Fin kQ=>(t.2.1,t.2.2)) (push (fun t=>(t.2.1,t.2.2.1,t.1)) Q'))=o (push (fun t=>(t.1,t.2.2.1)) Q'):=by
  rw [T]
  have:push (fun t:Fin kQ×Fin kU×Fin kV×X'=>(t.2.2.1,t.1)) Q' = push (_epc (Fin kQ) (Fin kV)) (push (fun t=>(t.1,t.2.2.1)) Q'):=by rw [T];rfl
  change o (push (fun t:Fin kQ×Fin kU×Fin kV×X'=>(t.2.2.1,t.1)) Q')=_
  rw [this,qa]
 have h6:push (fun t:Fin kU×Y'×Fin kQ=>t.2.2) (push (fun z=>(z.1.2.1,z.2.1,z.1.1)) jj) = push (fun t=>t.1) Q':=by rw [T];exact a (fun t=>t.1)
 have h7:push (fun t:Fin kV×Z'×Fin kQ=>t.2.2) (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) jj) = push (fun t=>t.1) Q':=by rw [T];exact a (fun t=>t.1)
 have h8:push (fun t:Fin kU×Fin kV×Fin kQ=>t.2.2) (push (fun t=>(t.2.1,t.2.2.1,t.1)) Q') = push (fun t=>t.1) Q':=by rw [T];rfl
 have h9:o (push Prod.snd (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) jj)) = o (push (fun z=>(((),z.2.1):Unit×Y')) jj):=by
  rw [T]
  let e:Y' ≃ (Unit×Y'):=
    { toFun:=fun y=>((),y)
      invFun:=fun uy=>uy.2
      left_inv:=fun _=>rfl
      right_inv:=fun ⟨⟨⟩,_⟩=>rfl }
  have:push (fun z=>(((),z.2.1):Unit×Y')) jj=push e (push (fun z=>z.2.1) jj):=by
    rw [T];rfl
  change o (push (fun z=>z.2.1) jj)=_
  rw [this,qa]
 have g0:o (push Prod.snd (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) jj)) = o (push (fun z=>(((),z.2.2):Unit×Z')) jj):=by
  rw [T]
  let e:Z' ≃ (Unit×Z'):=
    { toFun:=fun z=>((),z)
      invFun:=fun uz=>uz.2
      left_inv:=fun _=>rfl
      right_inv:=fun ⟨⟨⟩,_⟩=>rfl }
  have:push (fun z=>(((),z.2.2):Unit×Z')) jj=push e (push (fun z=>z.2.2) jj):=by
    rw [T];rfl
  change o (push (fun z=>z.2.2) jj)=_
  rw [this,qa]
 have g1:o (push (fun t:Fin kU×Y'×Fin kQ=>(t.2.1,t.2.2)) (push (fun z=>(z.1.2.1,z.2.1,z.1.1)) jj)) = o (push (fun z=>(z.1.1,z.2.1)) jj):=by
  rw [T]
  have:push (fun z=>(z.1.1,z.2.1)) jj = push (_epc Y' (Fin kQ)) (push (fun z=>(z.2.1,z.1.1)) jj):=by rw [T];rfl
  change o (push (fun z=>(z.2.1,z.1.1)) jj)=_
  rw [this,qa]
 have g2:o (push (fun t:Fin kV×Z'×Fin kQ=>(t.2.1,t.2.2)) (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) jj)) = o (push (fun z=>(z.1.1,z.2.2)) jj):=by
  rw [T]
  have:push (fun z=>(z.1.1,z.2.2)) jj = push (_epc Z' (Fin kQ)) (push (fun z=>(z.2.2,z.1.1)) jj):=by rw [T];rfl
  change o (push (fun z=>(z.2.2,z.1.1)) jj)=_
  rw [this,qa]
 have h2:o (push (fun z=>(z.1.2.1,z.2.1,z.1.1)) jj) = o (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) jj):=by
  let e:(Fin kU×Y'×Fin kQ) ≃ ((Fin kQ×Fin kU)×Y'):=
    { toFun:=fun t=>((t.2.2,t.1),t.2.1)
      invFun:=fun t=>(t.1.2,t.2,t.1.1)
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl }
  have:push (fun z=>((z.1.1,z.1.2.1),z.2.1)) jj=push e (push (fun z=>(z.1.2.1,z.2.1,z.1.1)) jj):=by
    rw [T];rfl
  rw [this,qa]
 have h3:o (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) jj) = o (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) jj):=by
  let e:(Fin kV×Z'×Fin kQ) ≃ ((Fin kQ×Fin kV)×Z'):=
    { toFun:=fun t=>((t.2.2,t.1),t.2.1)
      invFun:=fun t=>(t.1.2,t.2,t.1.1)
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl }
  have:push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) jj=push e (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) jj):=by
    rw [T];rfl
  rw [this,qa]
 have h4:o (push (fun t=>(t.2.1,t.2.2.1,t.1)) Q') = o (push (fun t=>(t.1,t.2.1,t.2.2.1)) Q'):=by
  let e:(Fin kU×Fin kV×Fin kQ) ≃ (Fin kQ×Fin kU×Fin kV):=
    { toFun:=fun t=>(t.2.2,t.1,t.2.1)
      invFun:=fun t=>(t.2.1,t.2.2,t.1)
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl }
  have:push (fun t=>(t.1,t.2.1,t.2.2.1)) Q'=push e (push (fun t=>(t.2.1,t.2.2.1,t.1)) Q'):=by
    rw [T];rfl
  rw [this,qa]
 dsimp [q8,z9,zl]
 rw [i,j,k,r,h0,h1,h6,h7,h8,h9,g0,g1,g2,h2,h3,h4]
 ring
lemma xr {A:Type} [FT A] {N:ℕ} {W:O->O×O->G} (hW:IsBC W) {b:G} (r:0<=b) (v:b<=1) {P:A×(O×Fin N)->G} (hP:qf P) :
  let PX:A×O->G:=push (fun t:A×(O×Fin N)=>(t.1,t.2.1)) P
  let jS:(A×(O×Fin N))×((O ⊕ Fin (N+1))×(O ⊕ Fin (N+1)))->G:=
    fun z=>P z.1*qz W N b z.1.2 z.2
  let j0:(A×O)×(O×O)->G:=fun z=>PX z.1*W z.1.2 z.2
  let j1:(A×(O×Fin N))×(Fin (N+1)×Fin (N+1))->G:=
    fun z=>P z.1*qp (g0 N) z.1.2 z.2
  o (push (fun z=>(z.1.1,z.2.1)) jS) = zn b+b*o (push (fun z=>(z.1.1,z.2.1)) j0) +(1-b)*o (push (fun z=>(z.1.1,z.2.1)) j1):=by
 classical
 intro PX jS j0 j1
 have e:qf PX:=qk hP
 have i:qf j0:=⟨fun z=>_mn (e.1 z.1) (hW.1 z.1.2 z.2),by
  rw [_sp]
  trans ∑ t,PX t*1
  · refine _sr (fun t _=> by dsimp [j0];rw [← _ms,hW.2 t.2])
  · simpa using e.2⟩
 have j:qf j1:=⟨fun z=>_mn (hP.1 z.1) ((wj (g0 N)).1 z.1.2 z.2),by
  rw [_sp]
  trans ∑ t,P t*1
  · refine _sr (fun t _=> by dsimp [j1];rw [← _ms,(wj (g0 N)).2 t.2])
  · simpa using hP.2⟩
 have h1:∀ a y,push (fun z=>(z.1.1,z.2.1)) j0 (a,y) = ∑ x:O,(∑ k:Fin N,P (a,x,k)) * ∑ z':O,W x (y,z'):=by
  intro a y;simp only [push,j0,_sp]
  rw [_ss a]
  · refine _sr (fun x _=>?_)
    rw [_ss y]
    · simp only [↓reduceIte];rw [← _ms];congr 1;simp only [PX,push,_sp];rw [_ss a]
      · rw [_ss x]
        · simp
        · intro x' _ hne;refine _sz (fun k _=>?_)
          have:(a,x')≠(a,x):=fun h=>hne (Prod.mk.inj h).2;simp [this]
        · exact _nu
      · intro a' _ hne;refine _sz (fun x' _=>_sz (fun k _=>?_))
        have:(a',x')≠(a,x):=fun h=>hne (Prod.mk.inj h).1;simp [this]
      · exact _nu
    · intro y' _ hne;refine _sz (fun z' _=>?_)
      have:(a,y')≠(a,y):=fun h=>hne (Prod.mk.inj h).2;simp [this]
    · exact _nu
  · intro a' _ hne;refine _sz (fun x _=>_sz (fun y' _=>_sz (fun z' _=>?_)))
    have:(a',y')≠(a,y):=fun h=>hne (Prod.mk.inj h).1;simp [this]
  · exact _nu
 have h2:∀ a s,push (fun z=>(z.1.1,z.2.1)) j1 (a,s) = ∑ x:O,∑ k:Fin N,P (a,x,k) * ∑ s₂:Fin (N+1),qp (g0 N) (x,k) (s,s₂):=by
  intro a s;simp only [push,j1,_sp]
  rw [_ss a]
  · refine _sr (fun x _=>_sr (fun k _=>?_))
    rw [_ss s]
    · simp only [↓reduceIte];rw [← _ms]
    · intro s' _ hne;refine _sz (fun s₂ _=>?_)
      have:(a,s')≠(a,s):=fun h=>hne (Prod.mk.inj h).2;simp [this]
    · exact _nu
  · intro a' _ hne;refine _sz (fun x _=>_sz (fun k _=>
      _sz (fun s' _=>_sz (fun s₂ _=>?_))))
    have:(a',s')≠(a,s):=fun h=>hne (Prod.mk.inj h).1;simp [this]
  · exact _nu
 have h0:push (fun z=>(z.1.1,z.2.1)) jS = fun ab=> match ab.2 with
    | Sum.inl y=>b*push (fun z=>(z.1.1,z.2.1)) j0 (ab.1,y)
    | Sum.inr s=>(1-b)*push (fun z=>(z.1.1,z.2.1)) j1 (ab.1,s):=by
  funext ⟨a,ys⟩
  rcases ys with y | s
  · dsimp only;rw [h1 a y];simp only [push,jS,_sp];rw [_ms,_ss a]
    · refine _sr (fun x _=>?_)
      rw [_sm,_ms]
      refine _sr (fun k _=>?_)
      rw [Fintype.sum_sum_type];have hr:∑ s₁:Fin (N+1),∑ z₂:O ⊕ Fin (N+1),(if (a,Sum.inr s₁)=(a,Sum.inl y) then P (a,x,k)*qz W N b (x,k) (Sum.inr s₁,z₂) else 0)=0:= _sz (fun _ _=>_sz (fun _ _=> by simp))
      rw [hr,_az,_ss y]
      · rw [Fintype.sum_sum_type];have h3:∑ s₂:Fin (N+1),(if (a,(Sum.inl y:O ⊕ Fin (N+1)))=(a,Sum.inl y) then P (a,x,k)*qz W N b (x,k) (Sum.inl y,Sum.inr s₂) else 0)=0:= _sz (fun _ _=> by simp [qz])
        rw [h3,_az,_ms,_ms]
        refine _sr (fun z' _=> by simp [qz];ring)
      · intro y' _ hne;refine _sz (fun _ _=>?_)
        have:(a,(Sum.inl y':O ⊕ Fin (N+1)))≠(a,Sum.inl y):=fun h=>hne (Sum.inl.inj (Prod.mk.inj h).2);simp [this]
      · exact _nu
    · intro a' _ hne;refine _sz (fun x _=>_sz (fun k _=>
        _sz (fun y' _=>_sz (fun z' _=>?_))))
      have:(a',y')≠(a,Sum.inl y):=fun h=>hne (Prod.mk.inj h).1;simp [this]
    · exact _nu
  · dsimp only;rw [h2 a s];simp only [push,jS,_sp];rw [_ms,_ss a]
    · refine _sr (fun x _=>?_)
      rw [_ms]
      refine _sr (fun k _=>?_)
      rw [Fintype.sum_sum_type];have hl:∑ y:O,∑ z₂:O ⊕ Fin (N+1),(if (a,Sum.inl y)=(a,Sum.inr s) then P (a,x,k)*qz W N b (x,k) (Sum.inl y,z₂) else 0)=0:= _sz (fun _ _=>_sz (fun _ _=> by simp))
      rw [hl,zero_add,_ss s]
      · rw [Fintype.sum_sum_type];have h4:∑ y₂:O,(if (a,(Sum.inr s:O ⊕ Fin (N+1)))=(a,Sum.inr s) then P (a,x,k)*qz W N b (x,k) (Sum.inr s,Sum.inl y₂) else 0)=0:= _sz (fun _ _=> by simp [qz])
        rw [h4,zero_add,_ms,_ms]
        refine _sr (fun s₂ _=> by simp [qz];ring)
      · intro s' _ hne;refine _sz (fun _ _=>?_)
        have:(a,(Sum.inr s':O ⊕ Fin (N+1)))≠(a,Sum.inr s):=fun h=>hne (Sum.inr.inj (Prod.mk.inj h).2);simp [this]
      · exact _nu
    · intro a' _ hne;refine _sz (fun x _=>_sz (fun k _=>
        _sz (fun y' _=>_sz (fun z' _=>?_))))
      have:(a',y')≠(a,Sum.inr s):=fun h=>hne (Prod.mk.inj h).1;simp [this]
    · exact _nu
 rw [h0]
 have q:=jt r v (qk (f:=fun z:(A×O)×(O×O)=>(z.1.1,z.2.1)) i) (qk (f:=fun z:(A×(O×Fin N))×(Fin (N+1)×Fin (N+1))=>(z.1.1,z.2.1)) j)
 dsimp only at q
 convert q using 2
 funext ⟨a,ys⟩;rcases ys with y | s <;> rfl
lemma qav {A:Type} [FT A] {N:ℕ} {W:O->O×O->G} (hW:IsBC W) {b:G} (j:0<=b) (k:b<=1) {P:A×(O×Fin N)->G} (hP:qf P) :
  let PX:A×O->G:=push (fun t:A×(O×Fin N)=>(t.1,t.2.1)) P
  let jS:(A×(O×Fin N))×((O ⊕ Fin (N+1))×(O ⊕ Fin (N+1)))->G:=
   fun z=>P z.1*qz W N b z.1.2 z.2
  let j0:(A×O)×(O×O)->G:=fun z=>PX z.1*W z.1.2 z.2
  let j1:(A×(O×Fin N))×(Fin (N+1)×Fin (N+1))->G:=
   fun z=>P z.1*qp (g0 N) z.1.2 z.2
  o (push (fun z=>(z.1.1,z.2.2)) jS) = zn b+b*o (push (fun z=>(z.1.1,z.2.2)) j0) +(1-b)*o (push (fun z=>(z.1.1,z.2.2)) j1):=by
 let i:O->O×O->G:=fun x yz=>W x (yz.2,yz.1)
 have q:IsBC i:=⟨fun x yz=>hW.1 x (yz.2,yz.1),fun x=>
  (_fse (_epc (O) (O)) _ _ (fun _=>rfl)).trans (hW.2 x)⟩
 have h:=xr q j k hP
 have r:push (fun z:(A×(O×Fin N))×((O ⊕ Fin (N+1))×(O ⊕ Fin (N+1)))=>(z.1.1,z.2.2)) (fun z=>P z.1*qz W N b z.1.2 z.2) = push (fun z:(A×(O×Fin N))×((O ⊕ Fin (N+1))×(O ⊕ Fin (N+1)))=>(z.1.1,z.2.1)) (fun z=>P z.1*qz i N b z.1.2 z.2):=by
  funext ⟨a,z⟩;simp only [push]
  let e:((A×(O×Fin N))×((O ⊕ Fin (N+1))×(O ⊕ Fin (N+1)))) ≃
      ((A×(O×Fin N))×((O ⊕ Fin (N+1))×(O ⊕ Fin (N+1)))):=
   { toFun:=fun t=>(t.1,(t.2.2,t.2.1))
     invFun:=fun t=>(t.1,(t.2.2,t.2.1))
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl }
  exact _fse e _ _ (fun ⟨axk,y₁,z₁⟩=> by
   dsimp [e,qz,i,qp];rcases y₁ with y | s₁ <;> rcases z₁ with z' | s₂ <;> simp [and_comm])
 have v:push (fun z:(A×O)×(O×O)=>(z.1.1,z.2.2)) (fun z=>push (fun t:A×(O×Fin N)=>(t.1,t.2.1)) P z.1*W z.1.2 z.2) = push (fun z:(A×O)×(O×O)=>(z.1.1,z.2.1)) (fun z=>push (fun t:A×(O×Fin N)=>(t.1,t.2.1)) P z.1*i z.1.2 z.2):=by
  funext ⟨a,z⟩;simp only [push]
  let e:((A×O)×(O×O)) ≃ ((A×O)×(O×O)):=
   { toFun:=fun t=>(t.1,(t.2.2,t.2.1))
     invFun:=fun t=>(t.1,(t.2.2,t.2.1))
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl }
  exact _fse e _ _ (fun ⟨ax,y₁,z₁⟩=> by dsimp [e,i])
 have h1:push (fun z:(A×(O×Fin N))×(Fin (N+1)×Fin (N+1))=>(z.1.1,z.2.2)) (fun z=>P z.1*qp (g0 N) z.1.2 z.2) = push (fun z:(A×(O×Fin N))×(Fin (N+1)×Fin (N+1))=>(z.1.1,z.2.1)) (fun z=>P z.1*qp (g0 N) z.1.2 z.2):=by
  funext ⟨a,s⟩;simp only [push]
  let e:((A×(O×Fin N))×(Fin (N+1)×Fin (N+1))) ≃
      ((A×(O×Fin N))×(Fin (N+1)×Fin (N+1))):=
   { toFun:=fun t=>(t.1,(t.2.2,t.2.1))
     invFun:=fun t=>(t.1,(t.2.2,t.2.1))
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl }
  exact _fse e _ _ (fun ⟨axk,s₁,s₂⟩=> by
   dsimp [e,qp];simp [and_comm])
 dsimp only at h ⊢
 rw [r,v,h1];exact h
lemma x4 {kQ kU kV N:ℕ} {W:O->O×O->G} (hW:IsBC W) {b:G} (i:0<=b) (j:b<=1) {P:Fin kQ×Fin kU×Fin kV×(O×Fin N)->G} (hP:qf P) :
  let PX:Fin kQ×Fin kU×Fin kV×O->G:=
   push (fun t:Fin kQ×Fin kU×Fin kV×(O×Fin N)=>(t.1,t.2.1,t.2.2.1,t.2.2.2.1)) P
  q8 (qz W N b) P = b*q8 W PX+(1-b)*q8 (qp (g0 N)) P:=by
 classical
 intro PX
 have k:∀ {A:Type} [FT A] (f:Fin kQ×Fin kU×Fin kV->A),o (push (fun z:(Fin kQ×Fin kU×Fin kV×(O×Fin N))×((O ⊕ Fin (N+1))×(O ⊕ Fin (N+1)))=>
     (f (z.1.1,z.1.2.1,z.1.2.2.1),z.2.1)) (fun z=>P z.1*qz W N b z.1.2.2.2 z.2)) =
   zn b +
   b*o (push (fun z:(Fin kQ×Fin kU×Fin kV×O)×(O×O)=>
     (f (z.1.1,z.1.2.1,z.1.2.2.1),z.2.1)) (fun z=>PX z.1*W z.1.2.2.2 z.2)) +
   (1-b)*o (push (fun z:(Fin kQ×Fin kU×Fin kV×(O×Fin N))×(Fin (N+1)×Fin (N+1))=>
     (f (z.1.1,z.1.2.1,z.1.2.2.1),z.2.1)) (fun z=>P z.1*qp (g0 N) z.1.2.2.2 z.2)):=by
  intro A _ f
  let PA:A×(O×Fin N)->G:=push (fun t:Fin kQ×Fin kU×Fin kV×(O×Fin N)=>
   (f (t.1,t.2.1,t.2.2.1),t.2.2.2)) P
  have h:=xr hW i j (qk (f:=fun t:Fin kQ×Fin kU×Fin kV×(O×Fin N)=>
   (f (t.1,t.2.1,t.2.2.1),t.2.2.2)) hP)
  have e:∀ {X' Y' Z':Type} [FT X'] [FT Y'] [FT Z'] (W':X' -> Y'×Z' -> G) (Q':Fin kQ×Fin kU×Fin kV×X' -> G),push (fun z:(Fin kQ×Fin kU×Fin kV×X')×(Y'×Z')=>(f (z.1.1,z.1.2.1,z.1.2.2.1),z.2.1)) (fun z=>Q' z.1*W' z.1.2.2.2 z.2) = push (fun z:(A×X')×(Y'×Z')=>(z.1.1,z.2.1)) (fun z=>push (fun t:Fin kQ×Fin kU×Fin kV×X'=>(f (t.1,t.2.1,t.2.2.1),t.2.2.2)) Q' z.1*W' z.1.2 z.2):=by
   intro X' Y' Z' _ _ _ W' Q';funext ⟨a,y⟩;simp only [push,_sp]
   trans ∑ q:Fin kQ,∑ u:Fin kU,∑ v:Fin kV,∑ x:X',
       if f (q,u,v)=a then Q' (q,u,v,x) * ∑ z:Z',W' x (y,z) else 0
   · refine _sr (fun q _=>_sr (fun u _=>
       _sr (fun v _=>_sr (fun x _=>?_))))
     by_cases hfa:f (q,u,v)=a
     · rw [if_pos hfa,_ss y]
       · rw [_ms];refine _sr (fun z _=> by simp [hfa])
       · intro y' _ hne;refine _sz (fun z _=>?_)
         have:(f (q,u,v),y')≠(a,y):=fun heq=>hne (Prod.mk.inj heq).2;simp [this]
       · exact _nu
     · rw [if_neg hfa];refine _sz (fun y' _=>_sz (fun z _=>?_))
       have:(f (q,u,v),y')≠(a,y):=fun heq=>hfa (Prod.mk.inj heq).1;simp [this]
   · symm
     rw [_ss a]
     · trans ∑ x:X',(∑ q:Fin kQ,∑ u:Fin kU,∑ v:Fin kV,if f (q,u,v)=a then Q' (q,u,v,x) else 0) *∑ z:Z',W' x (y,z)
       · refine _sr (fun x _=>?_)
         rw [_ss y]
         · simp only [↓reduceIte];rw [_ms];refine _sr (fun z _=>?_);congr 1
           refine _sr (fun q _=>_sr (fun u _=>
             _sr (fun v _=>?_)))
           rw [_ss x]
           · by_cases hfa:f (q,u,v)=a <;> simp [hfa]
           · intro x' _ hne;have:(f (q,u,v),x')≠(a,x):=fun heq=>hne (Prod.mk.inj heq).2;simp [this]
           · exact _nu
         · intro y' _ hne;refine _sz (fun z _=>?_)
           have:(a,y')≠(a,y):=fun heq=>hne (Prod.mk.inj heq).2;simp [this]
         · exact _nu
       · trans ∑ x:X',∑ q:Fin kQ,∑ u:Fin kU,∑ v:Fin kV,if f (q,u,v)=a then Q' (q,u,v,x) * ∑ z:Z',W' x (y,z) else 0
         · refine _sr (fun x _=>?_)
           simp_rw [_sm]
           refine _sr (fun q _=>_sr (fun u _=>
             _sr (fun v _=> by split_ifs;rfl;simp)))
         · rw [_cm];refine _sr (fun q _=>?_)
           rw [_cm];refine _sr (fun u _=>?_)
           rw [_cm]
     · intro a' _ hne;refine _sz (fun x _=>_sz (fun y' _=>_sz (fun z _=>?_)))
       have:(a',y')≠(a,y):=fun heq=>hne (Prod.mk.inj heq).1;simp [this]
     · exact _nu
  have h0:push (fun t:A×(O×Fin N)=>(t.1,t.2.1)) PA = push (fun t:Fin kQ×Fin kU×Fin kV×O=>(f (t.1,t.2.1,t.2.2.1),t.2.2.2)) PX:=by
   dsimp [PA,PX];rw [T,T];rfl
  dsimp only at h
  rw [e (qz W N b) P,e W PX,e (qp (g0 N)) P,← h0]
  exact h
 have r:∀ {A:Type} [FT A] (f:Fin kQ×Fin kU×Fin kV->A),o (push (fun z:(Fin kQ×Fin kU×Fin kV×(O×Fin N))×((O ⊕ Fin (N+1))×(O ⊕ Fin (N+1)))=>
     (f (z.1.1,z.1.2.1,z.1.2.2.1),z.2.2)) (fun z=>P z.1*qz W N b z.1.2.2.2 z.2)) =
   zn b +
   b*o (push (fun z:(Fin kQ×Fin kU×Fin kV×O)×(O×O)=>
     (f (z.1.1,z.1.2.1,z.1.2.2.1),z.2.2)) (fun z=>PX z.1*W z.1.2.2.2 z.2)) +
   (1-b)*o (push (fun z:(Fin kQ×Fin kU×Fin kV×(O×Fin N))×(Fin (N+1)×Fin (N+1))=>
     (f (z.1.1,z.1.2.1,z.1.2.2.1),z.2.2)) (fun z=>P z.1*qp (g0 N) z.1.2.2.2 z.2)):=by
  intro A _ f
  let PA:A×(O×Fin N)->G:=push (fun t:Fin kQ×Fin kU×Fin kV×(O×Fin N)=>
   (f (t.1,t.2.1,t.2.2.1),t.2.2.2)) P
  have h:=qav hW i j (qk (f:=fun t:Fin kQ×Fin kU×Fin kV×(O×Fin N)=>
   (f (t.1,t.2.1,t.2.2.1),t.2.2.2)) hP)
  have e:∀ {X' Y' Z':Type} [FT X'] [FT Y'] [FT Z'] (W':X' -> Y'×Z' -> G) (Q':Fin kQ×Fin kU×Fin kV×X' -> G),push (fun z:(Fin kQ×Fin kU×Fin kV×X')×(Y'×Z')=>(f (z.1.1,z.1.2.1,z.1.2.2.1),z.2.2)) (fun z=>Q' z.1*W' z.1.2.2.2 z.2) = push (fun z:(A×X')×(Y'×Z')=>(z.1.1,z.2.2)) (fun z=>push (fun t:Fin kQ×Fin kU×Fin kV×X'=>(f (t.1,t.2.1,t.2.2.1),t.2.2.2)) Q' z.1*W' z.1.2 z.2):=by
   intro X' Y' Z' _ _ _ W' Q';funext ⟨a,z⟩;simp only [push,_sp]
   trans ∑ q:Fin kQ,∑ u:Fin kU,∑ v:Fin kV,∑ x:X',
       if f (q,u,v)=a then Q' (q,u,v,x) * ∑ y:Y',W' x (y,z) else 0
   · refine _sr (fun q _=>_sr (fun u _=>
       _sr (fun v _=>_sr (fun x _=>?_))))
     by_cases hfa:f (q,u,v)=a
     · rw [if_pos hfa,_ms];refine _sr (fun y _=>?_)
       rw [_ss z]
       · simp [hfa]
       · intro z' _ hne;have:(f (q,u,v),z')≠(a,z):=fun heq=>hne (Prod.mk.inj heq).2;simp [this]
       · exact _nu
     · rw [if_neg hfa];refine _sz (fun y _=>_sz (fun z' _=>?_))
       have:(f (q,u,v),z')≠(a,z):=fun heq=>hfa (Prod.mk.inj heq).1;simp [this]
   · symm
     rw [_ss a]
     · trans ∑ x:X',(∑ q:Fin kQ,∑ u:Fin kU,∑ v:Fin kV,if f (q,u,v)=a then Q' (q,u,v,x) else 0) *∑ y:Y',W' x (y,z)
       · refine _sr (fun x _=>?_)
         rw [_ms];refine _sr (fun y _=>?_)
         rw [_ss z]
         · simp only [↓reduceIte];congr 1
           refine _sr (fun q _=>_sr (fun u _=>
             _sr (fun v _=>?_)))
           rw [_ss x]
           · by_cases hfa:f (q,u,v)=a <;> simp [hfa]
           · intro x' _ hne;have:(f (q,u,v),x')≠(a,x):=fun heq=>hne (Prod.mk.inj heq).2;simp [this]
           · exact _nu
         · intro z' _ hne;have:(a,z')≠(a,z):=fun heq=>hne (Prod.mk.inj heq).2;simp [this]
         · exact _nu
       · trans ∑ x:X',∑ q:Fin kQ,∑ u:Fin kU,∑ v:Fin kV,if f (q,u,v)=a then Q' (q,u,v,x) * ∑ y:Y',W' x (y,z) else 0
         · refine _sr (fun x _=>?_)
           simp_rw [_sm]
           refine _sr (fun q _=>_sr (fun u _=>
             _sr (fun v _=> by split_ifs;rfl;simp)))
         · rw [_cm];refine _sr (fun q _=>?_)
           rw [_cm];refine _sr (fun u _=>?_)
           rw [_cm]
     · intro a' _ hne;refine _sz (fun x _=>_sz (fun y _=>_sz (fun z' _=>?_)))
       have:(a',z')≠(a,z):=fun heq=>hne (Prod.mk.inj heq).1;simp [this]
     · exact _nu
  have h0:push (fun t:A×(O×Fin N)=>(t.1,t.2.1)) PA = push (fun t:Fin kQ×Fin kU×Fin kV×O=>(f (t.1,t.2.1,t.2.2.1),t.2.2.2)) PX:=by
   dsimp [PA,PX];rw [T,T];rfl
  dsimp only at h
  rw [e (qz W N b) P,e W PX,e (qp (g0 N)) P,← h0]
  exact h
 have h1:push (fun t:Fin kQ×Fin kU×Fin kV×O=>(t.1,t.2.1,t.2.2.1)) PX = push (fun t:Fin kQ×Fin kU×Fin kV×(O×Fin N)=>(t.1,t.2.1,t.2.2.1)) P:=by
  dsimp [PX];rw [T];rfl
 rw [wf (vo hW N i j) P,wf hW PX,wf (wj (g0 N)) P]
 rw [k (fun _=>()),r (fun _=>()),k (fun t=>t.1),r (fun t=>t.1),k (fun t=>(t.1,t.2.1)),r (fun t=>(t.1,t.2.2)),h1]
 ring
theorem xj {Y:Type*} [FT Y] {KY KZ:O->Y->G} {a:O->G} {B0:G} (h:∀ x y,0<KY x y) (h4:∀ x,∑ y:Y,KY x y=1) (i:∀ x y,KZ x y=KY (qu x) y) (g8:∀ x,a (qu x)=a x) {b:O->G} (e:qf b) (k:0<b 0) (u3:0<b 1) (u4:b 1=b 2) {N:ℕ} (_hN_pos:0<(N:G)) :
  let qY_s:=qb KY b
  let qZ_s:=qb KZ b
  let gx:O->G:=fun x=>
    -(1/2:G)*(∑ y:Y,KY x y*log (qY_s y)) -
    (1/2:G)*(∑ y:Y,KZ x y*log (qZ_s y))-a x
  let c:G:=gx 1-gx 0
  let DN:G:=log (N:G)-log (b 0)+log (1-b 0)
  0<c->0<DN->
  let lam:G:=DN/(DN+c)
  ∀ (p:O->G),qf p-> lam*kc KY KZ a B0 p+(1-lam)*(zn (p 0)+p 0*log (N:G))<= lam*kc KY KZ a B0 b+(1-lam)*(zn (b 0)+b 0*log (N:G)):=by
 intro qY_s qZ_s gx c DN hc hDN lam p hp
 have v0:b 0+b 1+b 2=1:=by
  have:=e.2;rw [_f3] at this;exact this
 have r:0<1-b 0:=by linarith
 have v:∀ y,0<qY_s y:=fun y=> by
  dsimp [qY_s,qb]
  rw [_f3]
  have h0:=mul_pos k (h 0 y)
  have h1:=_mn (e.1 1) (_lo (h 1 y))
  have h2:=_mn (e.1 2) (_lo (h 2 y))
  linarith
 have z:∀ y,0<qZ_s y:=fun y=> by
  dsimp [qZ_s,qb]
  have h3:∀ x,0<KZ x y:=fun x=> by rw [i];exact h _ _
  rw [_f3]
  have h0:=mul_pos k (h3 0)
  have h1:=_mn (e.1 1) (_lo (h3 1))
  have h2:=_mn (e.1 2) (_lo (h3 2))
  linarith
 have g4:∀ x,∑ y:Y,KZ x y=1:=fun x=> by simp_rw [i];exact h4 _
 have h5:∀ q:O->G,qf q-> ∑ y:Y,qb KY q y=1:=fun q hq=> by
  dsimp [qb];rw [_cm]
  trans ∑ x:O,q x
  · refine _sr (fun x _=> by rw [← _ms,h4 x,_mo])
  · exact hq.2
 have h6:∀ q:O->G,qf q-> ∑ y:Y,qb KZ q y=1:=fun q hq=> by
  dsimp [qb];rw [_cm]
  trans ∑ x:O,q x
  · refine _sr (fun x _=> by rw [← _ms,g4 x,_mo])
  · exact hq.2
 have g1:qZ_s=qY_s:=by
  funext y;dsimp [qZ_s,qY_s,qb]
  simp_rw [i]
  rw [_f3,_f3]
  simp only [qu,Equiv.coe_fn_mk]
  rw [u4];ring
 have k3:gx 1=gx 2:=by
  dsimp [gx];rw [g1]
  have v1:∀ y,KZ 1 y=KY 2 y:=fun y=> by rw [i];rfl
  have v2:∀ y,KZ 2 y=KY 1 y:=fun y=> by rw [i];rfl
  have u5:a 1=a 2:=by simpa [qu] using g8 2
  simp_rw [v1,v2];rw [u5];ring
 have g2:∀ q:O->G,qf q-> kc KY KZ a B0 q<=B0 + ∑ x:O,q x*gx x:=by
  intro q hq
  have g9:∀ y,0<=qb KY q y:=fun y=>
    _sn (fun x _=>_mn (hq.1 x) (_lo (h x y)))
  have k0:∀ y,0<=qb KZ q y:=fun y=>
    _sn (fun x _=>_mn (hq.1 x) (by rw [i];exact _lo (h _ y)))
  have e1:0<=klN (qb KY q) qY_s:= xo g9 (fun y=>_lo (v y)) (fun y hy=>_ab hy (_ng (v y))) (by rw [h5 q hq,h5 b e])
  have e2:0<=klN (qb KZ q) qZ_s:= xo k0 (fun y=>_lo (z y)) (fun y hy=>_ab hy (_ng (z y))) (by rw [h6 q hq,h6 b e])
  have v3:o (qb KY q)<=- ∑ x:O,q x * ∑ y:Y,KY x y*log (qY_s y):=by
    have u6:klN (qb KY q) qY_s=- o (qb KY q) - ∑ y:Y,qb KY q y*log (qY_s y):=by
      dsimp [klN,o,negMulLog];rw [← _sng,← _ssb]
      refine _sr (fun y _=>?_)
      by_cases h0:qb KY q y=0
      · simp [h0]
      · rw [if_neg h0,_ld h0 (_ng (v y))];ring
    have u0:∑ y:Y,qb KY q y*log (qY_s y) = ∑ x:O,q x * ∑ y:Y,KY x y*log (qY_s y):=by
      dsimp [qb];simp_rw [_sm,_ms];rw [_cm]
      refine _sr (fun x _=>_sr (fun y _=> by ring))
    linarith
  have e0:o (qb KZ q)<=- ∑ x:O,q x * ∑ y:Y,KZ x y*log (qZ_s y):=by
    have u6:klN (qb KZ q) qZ_s=- o (qb KZ q) - ∑ y:Y,qb KZ q y*log (qZ_s y):=by
      dsimp [klN,o,negMulLog];rw [← _sng,← _ssb]
      refine _sr (fun y _=>?_)
      by_cases h0:qb KZ q y=0
      · simp [h0]
      · rw [if_neg h0,_ld h0 (_ng (z y))];ring
    have u0:∑ y:Y,qb KZ q y*log (qZ_s y) = ∑ x:O,q x * ∑ y:Y,KZ x y*log (qZ_s y):=by
      dsimp [qb];simp_rw [_sm,_ms];rw [_cm]
      refine _sr (fun x _=>_sr (fun y _=> by ring))
    linarith
  have g5:∑ x:O,q x*gx x = -(1/2:G)*(∑ x:O,q x * ∑ y:Y,KY x y*log (qY_s y)) -(1/2:G)*(∑ x:O,q x * ∑ y:Y,KZ x y*log (qZ_s y)) -∑ x:O,q x*a x:=by
    dsimp [gx];simp_rw [mul_sub,_ssb,_ms];congr 1;congr 1 <;> refine _sr (fun x _=> by ring)
  dsimp [kc];linarith
 have k1:kc KY KZ a B0 b=B0 + ∑ x:O,b x*gx x:=by
  have hY:o qY_s=- ∑ x:O,b x * ∑ y:Y,KY x y*log (qY_s y):=by
    dsimp [o,negMulLog]
    trans - ∑ y:Y,qY_s y*log (qY_s y)
    · rw [← _sng];refine _sr (fun y _=> by ring)
    · congr 1;dsimp [qY_s,qb];simp_rw [_sm,_ms];rw [_cm]
      refine _sr (fun x _=>_sr (fun y _=> by ring))
  have hZ:o qZ_s=- ∑ x:O,b x * ∑ y:Y,KZ x y*log (qZ_s y):=by
    dsimp [o,negMulLog]
    trans - ∑ y:Y,qZ_s y*log (qZ_s y)
    · rw [← _sng];refine _sr (fun y _=> by ring)
    · congr 1;dsimp [qZ_s,qb];simp_rw [_sm,_ms];rw [_cm]
      refine _sr (fun x _=>_sr (fun y _=> by ring))
  have g5:∑ x:O,b x*gx x = -(1/2:G)*(∑ x:O,b x * ∑ y:Y,KY x y*log (qY_s y)) -(1/2:G)*(∑ x:O,b x * ∑ y:Y,KZ x y*log (qZ_s y)) -∑ x:O,b x*a x:=by
    dsimp [gx];simp_rw [mul_sub,_ssb,_ms];congr 1;congr 1 <;> refine _sr (fun x _=> by ring)
  dsimp [kc];linarith
 have g6:zn (p 0)<=- p 0*log (b 0)-(1-p 0)*log (1-b 0):=by
  have u7:p 0<=1:=by
    have:=hp.2;rw [_f3] at this;linarith [hp.1 1,hp.1 2]
  have h1:=wl (hp.1 0) k
  have h2:=wl (by linarith:0<=1-p 0) r
  dsimp [zn,negMulLog]
  have e3:- (p 0*log (p 0))<=- (p 0*log (b 0))-(p 0-b 0):=by
    by_cases h0:p 0=0
    · rw [h0];simp;linarith
    · rw [if_neg h0,_ld h0 (_ng k)] at h1;linarith
  have e4:- ((1-p 0)*log (1-p 0))<= - ((1-p 0)*log (1-b 0))-((1-p 0)-(1-b 0)):=by
    by_cases h0:1-p 0=0
    · rw [h0];simp;linarith
    · rw [if_neg h0,_ld h0 (_ng r)] at h2;linarith
  linarith
 have g7:zn (b 0)=- b 0*log (b 0)-(1-b 0)*log (1-b 0):=by
  dsimp [zn,negMulLog];ring
 have j:0<DN+c:=by linarith
 have u1:0<=lam:=_dn (_lo hDN) (_lo j)
 have g0:1-lam=c/(DN+c):=by
  dsimp [lam];rw [one_sub_div (_ng j)];congr 1;ring
 have h8:0<=1-lam:=by rw [g0];exact _dn (_lo hc) (_lo j)
 have k2:lam*(gx 0-gx 1)+(1-lam)*DN=0:=by
  rw [g0];dsimp [lam,c];field_simp [_ng j];ring
 have u8 : lam*(∑ x:O,p x*gx x)+(1-lam)*(p 0*DN-log (1-b 0)) = lam*(∑ x:O,b x*gx x)+(1-lam)*(b 0*DN-log (1-b 0)):=by
  rw [_f3,_f3,← k3]
  have g3:p 1+p 2=1-p 0:=by
    have:=hp.2;rw [_f3] at this;linarith
  have h9:b 1+b 2=1-b 0:=by linarith
  have u2 : (lam*(p 0*gx 0+p 1*gx 1+p 2*gx 1)+(1-lam)*(p 0*DN-log (1-b 0))) -(lam*(b 0*gx 0+b 1*gx 1+b 2*gx 1) +(1-lam)*(b 0*DN-log (1-b 0))) = (p 0-b 0)*(lam*(gx 0-gx 1)+(1-lam)*DN):=by
    have h1:p 0*gx 0+p 1*gx 1+p 2*gx 1=p 0*gx 0+(1-p 0)*gx 1:=by
      have:=congrArg (· * gx 1) g3;linarith
    have h2:b 0*gx 0+b 1*gx 1+b 2*gx 1=b 0*gx 0+(1-b 0)*gx 1:=by
      have:=congrArg (· * gx 1) h9;linarith
    rw [h1,h2];ring
  rw [k2,mul_zero] at u2;linarith
 have h1:=_ml (g2 p hp) u1
 have h2:=_ml g6 h8
 have h7:∀ t:G,- t*log (b 0)-(1-t)*log (1-b 0)+t*log (N:G) = t*DN-log (1-b 0):=fun t=> by dsimp [DN];ring
 have e5:(1-lam)*(zn (p 0)+p 0*log (N:G))<= (1-lam)*(p 0*DN-log (1-b 0)):=by
  rw [← h7 (p 0)];linarith
 have u9 : lam*kc KY KZ a B0 b+(1-lam)*(zn (b 0)+b 0*log (N:G)) = lam*(B0 + ∑ x:O,b x*gx x)+(1-lam)*(b 0*DN-log (1-b 0)):=by
  rw [k1,g7,← h7 (b 0)]
 linarith
lemma jp {α β β':Type*} [FT α] [FT β] [FT β'] (eb:β ≃ β') (q:α×β -> G) : mi (push (Equiv.prodCongr (Equiv.refl α) eb) q)=mi q:=by
 rw [z7,z7];congr 1;dsimp [z9]
 have a:push Prod.fst (push (Equiv.prodCongr (Equiv.refl α) eb) q)=push Prod.fst q:=by
  rw [T];rfl
 have b:o (push Prod.snd (push (Equiv.prodCongr (Equiv.refl α) eb) q))=o (push Prod.snd q):=by
  rw [T]
  have:push (Prod.snd ∘ ⇑(Equiv.prodCongr (Equiv.refl α) eb)) q=push eb (push Prod.snd q):=by
   rw [T];rfl
  rw [this,qa]
 rw [a,b,qa]
lemma xs {α β β' γ:Type*} [FT α] [FT β] [FT β'] [FT γ] (eb:β ≃ β') (q:α×β×γ -> G) :
  let e3:(α×β×γ) ≃ (α×β'×γ):=
   { toFun:=fun t=>(t.1,eb t.2.1,t.2.2)
     invFun:=fun t=>(t.1,eb.symm t.2.1,t.2.2)
     left_inv:=fun ⟨_,_,_⟩=> by simp
     right_inv:=fun ⟨_,_,_⟩=> by simp }
  cmi (push e3 q)=cmi q:=by
 intro e3
 rw [zp,zp];congr 1
 dsimp [zl]
 have a:push (fun t:α×β'×γ=>(t.1,t.2.2)) (push e3 q)=push (fun t=>(t.1,t.2.2)) q:=by
  rw [T];rfl
 have b:o (push (fun t:α×β'×γ=>(t.2.1,t.2.2)) (push e3 q)) = o (push (fun t=>(t.2.1,t.2.2)) q):=by
  rw [T]
  have:push ((fun t:α×β'×γ=>(t.2.1,t.2.2)) ∘ e3) q = push (Equiv.prodCongr eb (Equiv.refl γ)) (push (fun t=>(t.2.1,t.2.2)) q):=by
   rw [T];rfl
  rw [this,qa]
 have e:push (fun t:α×β'×γ=>t.2.2) (push e3 q)=push (fun t=>t.2.2) q:=by
  rw [T];rfl
 rw [a,b,e,qa]
lemma kj {A B C A' B' C':Type*} [FT A] [FT B] [FT C] [FT A'] [FT B'] [FT C'] (fX:A ≃ A') (fY:B ≃ B') (fZ:C ≃ C') (K:A->B×C->G) : martonInnerBound (fun x' yz'=>K (fX.symm x') (fY.symm yz'.1,fZ.symm yz'.2)) ⊆ martonInnerBound K:=by
 refine closure_mono (fun p hp=>?_)
 rcases hp with ⟨hp1,hp2,kQ,kU,kV,P',hP'nn,hP'sum,h1,h2,h3,h4⟩
 let b:(Fin kQ×Fin kU×Fin kV×A) ≃ (Fin kQ×Fin kU×Fin kV×A'):=
  { toFun:=fun t=>(t.1,t.2.1,t.2.2.1,fX t.2.2.2)
    invFun:=fun t=>(t.1,t.2.1,t.2.2.1,fX.symm t.2.2.2)
    left_inv:=fun ⟨q,u,v,x⟩=> by simp
    right_inv:=fun ⟨q,u,v,x'⟩=> by simp }
 let P:Fin kQ×Fin kU×Fin kV×A->G:=fun t=>P' (b t)
 have r:∀ t,0<=P t:=fun t=>hP'nn (b t);have e:∑ t,P t=1:=(_fse b P P' (fun _=>rfl)).trans hP'sum
 let i:(Fin kQ×Fin kU×Fin kV×A')×(B'×C')->G:=
  fun z=>P' z.1*K (fX.symm z.1.2.2.2) (fY.symm z.2.1,fZ.symm z.2.2)
 let j:(Fin kQ×Fin kU×Fin kV×A)×(B×C)->G:=
  fun z=>P z.1*K z.1.2.2.2 z.2
 let k:((Fin kQ×Fin kU×Fin kV×A)×(B×C)) ≃ ((Fin kQ×Fin kU×Fin kV×A')×(B'×C')):=
  { toFun:=fun z=>(b z.1,(fY z.2.1,fZ z.2.2))
    invFun:=fun z=>(b.symm z.1,(fY.symm z.2.1,fZ.symm z.2.2))
    left_inv:=fun ⟨⟨q,u,v,x⟩,y,z⟩=> by simp [b]
    right_inv:=fun ⟨⟨q,u,v,x'⟩,y',z'⟩=> by simp [b] }
 have a:push k j=i:=by
  funext ⟨⟨q,u,v,x'⟩,y',z'⟩;rw [zb];dsimp [j,i,P,k,b];simp
 have h0:mi (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) i) = mi (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) j):=by
  rw [← a,T];have:push ((fun z:(Fin kQ×Fin kU×Fin kV×A')×(B'×C')=>((z.1.1,z.1.2.1),z.2.1)) ∘ k) j = push (Equiv.prodCongr (Equiv.refl (Fin kQ×Fin kU)) fY) (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) j):=(by rw [T];rfl);rw [this];exact jp fY _
 have h5:mi (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) i) = mi (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) j):=by
  rw [← a,T];have:push ((fun z:(Fin kQ×Fin kU×Fin kV×A')×(B'×C')=>((z.1.1,z.1.2.2.1),z.2.2)) ∘ k) j = push (Equiv.prodCongr (Equiv.refl (Fin kQ×Fin kV)) fZ) (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) j):=(by rw [T];rfl);rw [this];exact jp fZ _
 have h6:cmi (push (fun z=>(z.1.2.1,z.2.1,z.1.1)) i) = cmi (push (fun z=>(z.1.2.1,z.2.1,z.1.1)) j):=by
  rw [← a,T]
  let e3:(Fin kU×B×Fin kQ) ≃ (Fin kU×B'×Fin kQ):=
    { toFun:=fun t=>(t.1,fY t.2.1,t.2.2)
      invFun:=fun t=>(t.1,fY.symm t.2.1,t.2.2)
      left_inv:=fun ⟨_,_,_⟩=> by simp
      right_inv:=fun ⟨_,_,_⟩=> by simp }
  have:push ((fun z:(Fin kQ×Fin kU×Fin kV×A')×(B'×C')=>(z.1.2.1,z.2.1,z.1.1)) ∘ k) j = push e3 (push (fun z=>(z.1.2.1,z.2.1,z.1.1)) j):=(by rw [T];rfl);rw [this];exact xs fY _
 have h7:cmi (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) i) = cmi (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) j):=by
  rw [← a,T]
  let e3:(Fin kV×C×Fin kQ) ≃ (Fin kV×C'×Fin kQ):=
    { toFun:=fun t=>(t.1,fZ t.2.1,t.2.2)
      invFun:=fun t=>(t.1,fZ.symm t.2.1,t.2.2)
      left_inv:=fun ⟨_,_,_⟩=> by simp
      right_inv:=fun ⟨_,_,_⟩=> by simp }
  have:push ((fun z:(Fin kQ×Fin kU×Fin kV×A')×(B'×C')=>(z.1.2.2.1,z.2.2,z.1.1)) ∘ k) j = push e3 (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) j):=(by rw [T];rfl);rw [this];exact xs fZ _
 have h8:push (fun t:Fin kQ×Fin kU×Fin kV×A'=>(t.2.1,t.2.2.1,t.1)) P' = push (fun t:Fin kQ×Fin kU×Fin kV×A=>(t.2.1,t.2.2.1,t.1)) P:=by
  have h:push b P=P':=(by funext t';rw [zb];dsimp [P];simp);rw [← h,T];rfl
 refine ⟨hp1,hp2,kQ,kU,kV,P,r,e,?_⟩
 change p.1<=mi (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) j)/\ p.2<=mi (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) j)/\ p.1+p.2<=mi (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) j) +cmi (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) j) -cmi (push (fun t=>(t.2.1,t.2.2.1,t.1)) P)/\ p.1+p.2<=cmi (push (fun z=>(z.1.2.1,z.2.1,z.1.1)) j) +mi (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) j) -cmi (push (fun t=>(t.2.1,t.2.2.1,t.1)) P)
 rw [← h0,← h5,← h6,← h7,← h8];exact ⟨h1,h2,h3,h4⟩
lemma jf {X Y Z X' Y' Z':Type*} [FT X] [FT Y] [FT Z] [FT X'] [FT Y'] [FT Z'] (eX:X ≃ X') (eY:Y ≃ Y') (eZ:Z ≃ Z') (W:X->Y×Z->G) :
   let W':X' -> Y'×Z' -> G:=fun x' yz'=>W (eX.symm x') (eY.symm yz'.1,eZ.symm yz'.2)
   martonInnerBound W'=martonInnerBound W:=by
 intro W'
 apply Set.Subset.antisymm
 · exact kj eX eY eZ W
 · have h:=kj eX.symm eY.symm eZ.symm W'
   have a:(fun x yz=>W' (eX x) (eY yz.1,eZ yz.2))=W:=by
    funext x ⟨y,z⟩;dsimp [W'];simp
   simpa [a] using h
lemma kz {A₁ A₂ B:Type*} [FT A₁] [FT A₂] [FT B] {p:(A₁×A₂)×B->G} (hp:∀ x,0<=p x) : z9 (push (fun t:(A₁×A₂)×B=>(t.1.2,t.2)) p)<=z9 p:=by
 let q:A₁×B×A₂ -> G:=push (fun t:(A₁×A₂)×B=>(t.1.1,t.2,t.1.2)) p
 have a:0<=zl q:=ww (qe hp)
 have b:o (push (fun t:A₁×B×A₂=>(t.1,t.2.2)) q)=o (push Prod.fst p):=by
  dsimp [q];rw [T];have:push (fun t:(A₁×A₂)×B=>(t.1.1,t.1.2)) p=push Prod.fst p:=rfl;exact congrArg o this
 have h:o (push (fun t:A₁×B×A₂=>(t.2.1,t.2.2)) q) = o (push (fun t:(A₁×A₂)×B=>(t.1.2,t.2)) p):=by
  dsimp [q];rw [T]
  have:push (fun t:(A₁×A₂)×B=>(t.2,t.1.2)) p = push (_epc A₂ B) (push (fun t:(A₁×A₂)×B=>(t.1.2,t.2)) p):=by
   rw [T];rfl
  change o (push (fun t:(A₁×A₂)×B=>(t.2,t.1.2)) p)=_
  rw [this,qa]
 have i:o q=o p:=by
  let e:((A₁×A₂)×B) ≃ (A₁×B×A₂):=
   { toFun:=fun t=>(t.1.1,t.2,t.1.2)
     invFun:=fun t=>((t.1,t.2.2),t.2.1)
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl }
  have:q=push e p:=rfl;rw [this,qa]
 have j:push (fun t:A₁×B×A₂=>t.2.2) q = push Prod.fst (push (fun t:(A₁×A₂)×B=>(t.1.2,t.2)) p):=by
  dsimp [q];rw [T,T];rfl
 have k:push Prod.snd (push (fun t:(A₁×A₂)×B=>(t.1.2,t.2)) p)=push Prod.snd p:=by
  rw [T];rfl
 dsimp [zl] at a;dsimp [z9];rw [b,h,i,j] at a;rw [k];linarith
lemma qac {A B₁ B₂:Type*} [FT A] [FT B₁] [FT B₂] {p:A×(B₁×B₂)->G} (hp:∀ x,0<=p x) : z9 (push (fun t:A×(B₁×B₂)=>(t.1,t.2.2)) p)<=z9 p:=by
 let a:(B₁×B₂)×A->G:=push (_epc A (B₁×B₂)) p
 have h:=kz (p:=a) (qe hp)
 have k:z9 (push (fun t:(B₁×B₂)×A=>(t.1.2,t.2)) a) = z9 (push (fun t:A×(B₁×B₂)=>(t.1,t.2.2)) p):=by
  let r:=push (fun t:A×(B₁×B₂)=>(t.1,t.2.2)) p
  have i:push (fun t:(B₁×B₂)×A=>(t.1.2,t.2)) a=push (_epc A B₂) r:=by
   dsimp [a,r];rw [T,T];rfl
  rw [i];unfold z9;have b:push Prod.fst (push (_epc A B₂) r)=push Prod.snd r:=(by rw [T];rfl);have e:push Prod.snd (push (_epc A B₂) r)=push Prod.fst r:=(by rw [T];rfl);rw [b,e,qa];ring
 have q:z9 a=z9 p:=by
  dsimp [z9];have b:push Prod.fst a=push Prod.snd p:=(by dsimp [a];rw [T];rfl);have e:push Prod.snd a=push Prod.fst p:=(by dsimp [a];rw [T];rfl);have j:o a=o p:=qa (_epc A (B₁×B₂)) p
  rw [b,e,j];ring
 linarith
lemma x6 {A B₁ B₂ C₁ C₂:Type*} [FT A] [FT B₁] [FT B₂] [FT C₁] [FT C₂] {b:G} (e:0<=b) (i:b<=1) {q00:A×(B₁×C₁)->G} (j:qf q00) {q01:A×(B₁×C₂)->G} (k:qf q01) {q10:A×(B₂×C₁)->G} (r:qf q10) {q11:A×(B₂×C₂)->G} (v:qf q11) :
   let q:A×((B₁ ⊕ B₂)×(C₁ ⊕ C₂))->G:=fun abc=>
     match abc.2 with
     | (Sum.inl b₁,Sum.inl c₁)=>b*b*q00 (abc.1,(b₁,c₁))
     | (Sum.inl b₁,Sum.inr c₂)=>b*(1-b)*q01 (abc.1,(b₁,c₂))
     | (Sum.inr b₂,Sum.inl c₁)=>(1-b)*b*q10 (abc.1,(b₂,c₁))
     | (Sum.inr b₂,Sum.inr c₂)=>(1-b)*(1-b)*q11 (abc.1,(b₂,c₂))
   o q=2*zn b +b*b*o q00+b*(1-b)*o q01 +(1-b)*b*o q10+(1-b)*(1-b)*o q11:=by
 intro q
 let r0:(A×B₁)×(C₁ ⊕ C₂)->G:=fun abc=>
   match abc.2 with
   | Sum.inl c₁=>b*q00 (abc.1.1,(abc.1.2,c₁))
   | Sum.inr c₂=>(1-b)*q01 (abc.1.1,(abc.1.2,c₂))
 let r1:(A×B₂)×(C₁ ⊕ C₂)->G:=fun abc=>
   match abc.2 with
   | Sum.inl c₁=>b*q10 (abc.1.1,(abc.1.2,c₁))
   | Sum.inr c₂=>(1-b)*q11 (abc.1.1,(abc.1.2,c₂))
 let x:((A×B₁)×C₁) ≃ (A×(B₁×C₁)):=Equiv.prodAssoc A B₁ C₁
 let y:((A×B₁)×C₂) ≃ (A×(B₁×C₂)):=Equiv.prodAssoc A B₁ C₂
 let z:((A×B₂)×C₁) ≃ (A×(B₂×C₁)):=Equiv.prodAssoc A B₂ C₁
 let h0:((A×B₂)×C₂) ≃ (A×(B₂×C₂)):=Equiv.prodAssoc A B₂ C₂
 have h3:qf (fun t:(A×B₁)×C₁=>q00 (x t)):= ⟨fun t=>j.1 _,(_fse x _ q00 (fun _=>rfl)).trans j.2⟩
 have h4:qf (fun t:(A×B₁)×C₂=>q01 (y t)):= ⟨fun t=>k.1 _,(_fse y _ q01 (fun _=>rfl)).trans k.2⟩
 have h5:qf (fun t:(A×B₂)×C₁=>q10 (z t)):= ⟨fun t=>r.1 _,(_fse z _ q10 (fun _=>rfl)).trans r.2⟩
 have h6:qf (fun t:(A×B₂)×C₂=>q11 (h0 t)):= ⟨fun t=>v.1 _,(_fse h0 _ q11 (fun _=>rfl)).trans v.2⟩
 have h7:o r0=zn b+b*o q00+(1-b)*o q01:=by
   have h:=jt e i h3 h4
   dsimp only at h
   have h1:o (fun t:(A×B₁)×C₁=>q00 (x t))=o q00:= _fse x _ _ (fun _=>rfl)
   have h2:o (fun t:(A×B₁)×C₂=>q01 (y t))=o q01:= _fse y _ _ (fun _=>rfl)
   rw [h1,h2] at h
   convert h using 2
   funext ⟨⟨a,b₁⟩,c⟩;rcases c with c₁ | c₂ <;> rfl
 have h8:o r1=zn b+b*o q10+(1-b)*o q11:=by
   have h:=jt e i h5 h6
   dsimp only at h
   have h1:o (fun t:(A×B₂)×C₁=>q10 (z t))=o q10:= _fse z _ _ (fun _=>rfl)
   have h2:o (fun t:(A×B₂)×C₂=>q11 (h0 t))=o q11:= _fse h0 _ _ (fun _=>rfl)
   rw [h1,h2] at h
   convert h using 2
   funext ⟨⟨a,b₂⟩,c⟩;rcases c with c₁ | c₂ <;> rfl
 have h9:∑ t,r0 t=1:=by
   rw [_sp]
   trans (∑ ab:A×B₁,b * ∑ c₁:C₁,q00 (ab.1,(ab.2,c₁))) +(∑ ab:A×B₁,(1-b) * ∑ c₂:C₂,q01 (ab.1,(ab.2,c₂)))
   · rw [← _sa]
     refine _sr (fun ab _=>?_)
     rw [Fintype.sum_sum_type];simp [r0,_ms]
   · rw [← _ms,← _ms];have s0:∑ ab:A×B₁,∑ c₁:C₁,q00 (ab.1,(ab.2,c₁))=1:= (_sp (fun t:(A×B₁)×C₁=>q00 (x t))).symm.trans h3.2;have s1:∑ ab:A×B₁,∑ c₂:C₂,q01 (ab.1,(ab.2,c₂))=1:= (_sp (fun t:(A×B₁)×C₂=>q01 (y t))).symm.trans h4.2;rw [s0,s1];ring
 have g0:∑ t,r1 t=1:=by
   rw [_sp]
   trans (∑ ab:A×B₂,b * ∑ c₁:C₁,q10 (ab.1,(ab.2,c₁))) +(∑ ab:A×B₂,(1-b) * ∑ c₂:C₂,q11 (ab.1,(ab.2,c₂)))
   · rw [← _sa]
     refine _sr (fun ab _=>?_)
     rw [Fintype.sum_sum_type];simp [r1,_ms]
   · rw [← _ms,← _ms];have s0:∑ ab:A×B₂,∑ c₁:C₁,q10 (ab.1,(ab.2,c₁))=1:= (_sp (fun t:(A×B₂)×C₁=>q10 (z t))).symm.trans h5.2;have s1:∑ ab:A×B₂,∑ c₂:C₂,q11 (ab.1,(ab.2,c₂))=1:= (_sp (fun t:(A×B₂)×C₂=>q11 (h0 t))).symm.trans h6.2;rw [s0,s1];ring
 have g1:∀ t,0<=r0 t:=fun ⟨⟨a,b₁⟩,c⟩=> by
   rcases c with c₁ | c₂ <;> dsimp [r0]
   · exact _mn e (j.1 _)
   · exact _mn (by linarith) (k.1 _)
 have g2:∀ t,0<=r1 t:=fun ⟨⟨a,b₂⟩,c⟩=> by
   rcases c with c₁ | c₂ <;> dsimp [r1]
   · exact _mn e (r.1 _)
   · exact _mn (by linarith) (v.1 _)
 change ∑ t:A×((B₁ ⊕ B₂)×(C₁ ⊕ C₂)),negMulLog (q t)=_
 rw [_sp]
 trans (∑ a:A,∑ b₁:B₁,∑ c:C₁ ⊕ C₂,negMulLog (b*r0 ((a,b₁),c))) +(∑ a:A,∑ b₂:B₂,∑ c:C₁ ⊕ C₂,negMulLog ((1-b)*r1 ((a,b₂),c)))
 · rw [← _sa]
   refine _sr (fun a _=>?_)
   rw [_sp,Fintype.sum_sum_type]
   congr 1
   · refine _sr (fun b₁ _=>_sr (fun c _=>?_))
     rcases c with c₁ | c₂ <;> dsimp [q,r0] <;> ring_nf
   · refine _sr (fun b₂ _=>_sr (fun c _=>?_))
     rcases c with c₁ | c₂ <;> dsimp [q,r1] <;> ring_nf
 · have hA:(∑ a:A,∑ b₁:B₁,∑ c:C₁ ⊕ C₂,negMulLog (b*r0 ((a,b₁),c))) = o (fun t=>b*r0 t):=by
     dsimp [o];rw [_sp,_sp]
   have hB:(∑ a:A,∑ b₂:B₂,∑ c:C₁ ⊕ C₂,negMulLog ((1-b)*r1 ((a,b₂),c))) = o (fun t=>(1-b)*r1 t):=by
     dsimp [o];rw [_sp,_sp]
   rw [hA,hB,js e g1,js (by linarith) g2,h9,g0,_om,_om,h7,h8]
   dsimp [zn];ring
lemma zh {A D:Type*} [FT A] [FT D] (r:A×D->G) (a:A) : push Prod.fst r a=∑ d:D,r (a,d):=by
 classical
 dsimp [push];rw [_sp,_ss a]
 · simp
 · intro a' _ hne;refine _sz (fun _ _=> by simp [hne])
 · exact _nu
lemma wm {A D:Type*} [FT A] [FT D] (r:A×D->G) (d:D) : push Prod.snd r d=∑ a:A,r (a,d):=by
 classical
 dsimp [push];rw [_sp]
 refine _sr (fun a _=>?_)
 rw [_ss d]
 · simp
 · intro d' _ hne;simp [hne]
 · exact _nu
lemma jv {A B₁ B₂ C₁ C₂:Type*} [FT A] [FT B₁] [FT B₂] [FT C₁] [FT C₂] {e:G} (i:0<=e) (j:e<=1) {q00:A×(B₁×C₁)->G} (k:qf q00) {q01:A×(B₁×C₂)->G} (r:qf q01) {q10:A×(B₂×C₁)->G} (t:qf q10) {q11:A×(B₂×C₂)->G} (v:qf q11) (x:push Prod.fst q01=push Prod.fst q00) (y:push Prod.fst q10=push Prod.fst q00) (z:push Prod.fst q11=push Prod.fst q00) :
  let q:A×((B₁ ⊕ B₂)×(C₁ ⊕ C₂))->G:=fun abc=>
   match abc.2 with
   | (Sum.inl b₁,Sum.inl c₁)=>e*e*q00 (abc.1,(b₁,c₁))
   | (Sum.inl b₁,Sum.inr c₂)=>e*(1-e)*q01 (abc.1,(b₁,c₂))
   | (Sum.inr b₂,Sum.inl c₁)=>(1-e)*e*q10 (abc.1,(b₂,c₁))
   | (Sum.inr b₂,Sum.inr c₂)=>(1-e)*(1-e)*q11 (abc.1,(b₂,c₂))
  z9 q=e*e*z9 q00+e*(1-e)*z9 q01 +(1-e)*e*z9 q10+(1-e)*(1-e)*z9 q11:=by
 intro q
 have h1:push Prod.fst q=push Prod.fst q00:=by
  funext a
  rw [zh q,_sp,Fintype.sum_sum_type]
  have hL:∑ b₁:B₁,∑ c:C₁ ⊕ C₂,q (a,(Sum.inl b₁,c)) = e*e*push Prod.fst q00 a+e*(1-e)*push Prod.fst q01 a:=by
   trans (∑ b₁:B₁,∑ c₁:C₁,e*e*q00 (a,(b₁,c₁))) +(∑ b₁:B₁,∑ c₂:C₂,e*(1-e)*q01 (a,(b₁,c₂)))
   · rw [← _sa]
     refine _sr (fun b₁ _=>Fintype.sum_sum_type _)
   · simp_rw [← _ms];rw [zh q00,zh q01,_sp,_sp]
  have hR:∑ b₂:B₂,∑ c:C₁ ⊕ C₂,q (a,(Sum.inr b₂,c)) = (1-e)*e*push Prod.fst q10 a+(1-e)*(1-e)*push Prod.fst q11 a:=by
   trans (∑ b₂:B₂,∑ c₁:C₁,(1-e)*e*q10 (a,(b₂,c₁))) +(∑ b₂:B₂,∑ c₂:C₂,(1-e)*(1-e)*q11 (a,(b₂,c₂)))
   · rw [← _sa]
     refine _sr (fun b₂ _=>Fintype.sum_sum_type _)
   · simp_rw [← _ms];rw [zh q10,zh q11,_sp,_sp]
  rw [hL,hR,x,y,z];ring
 have h2:o (push Prod.snd q)=2*zn e +e*e*o (push Prod.snd q00)+e*(1-e)*o (push Prod.snd q01) +(1-e)*e*o (push Prod.snd q10)+(1-e)*(1-e)*o (push Prod.snd q11):=by
  have h0:∀ bc:(B₁ ⊕ B₂)×(C₁ ⊕ C₂),push Prod.snd q bc =
     match bc with
     | (Sum.inl b₁,Sum.inl c₁)=>e*e*push Prod.snd q00 (b₁,c₁)
     | (Sum.inl b₁,Sum.inr c₂)=>e*(1-e)*push Prod.snd q01 (b₁,c₂)
     | (Sum.inr b₂,Sum.inl c₁)=>(1-e)*e*push Prod.snd q10 (b₂,c₁)
     | (Sum.inr b₂,Sum.inr c₂)=>(1-e)*(1-e)*push Prod.snd q11 (b₂,c₂):=by
   intro ⟨b,c⟩;rcases b with b₁ | b₂ <;> rcases c with c₁ | c₂ <;> (dsimp only;rw [wm,wm];dsimp [q];rw [_ms])
  have h4:=x6 i j (q00:=fun ud:Unit×(B₁×C₁)=>push Prod.snd q00 ud.2) ⟨fun _=>qe k.1 _,(_fse (Equiv.punitProd _) _ _ (fun _=>rfl)).trans (qk k).2⟩ (q01:=fun ud:Unit×(B₁×C₂)=>push Prod.snd q01 ud.2) ⟨fun _=>qe r.1 _,(_fse (Equiv.punitProd _) _ _ (fun _=>rfl)).trans (qk r).2⟩ (q10:=fun ud:Unit×(B₂×C₁)=>push Prod.snd q10 ud.2) ⟨fun _=>qe t.1 _,(_fse (Equiv.punitProd _) _ _ (fun _=>rfl)).trans (qk t).2⟩ (q11:=fun ud:Unit×(B₂×C₂)=>push Prod.snd q11 ud.2) ⟨fun _=>qe v.1 _,(_fse (Equiv.punitProd _) _ _ (fun _=>rfl)).trans (qk v).2⟩
  dsimp only at h4
  have h3:o (push Prod.snd q00)=o (fun ud:Unit×(B₁×C₁)=>push Prod.snd q00 ud.2):= (_fse (Equiv.punitProd _) _ _ (fun _=>rfl)).symm
  have h5:o (push Prod.snd q01)=o (fun ud:Unit×(B₁×C₂)=>push Prod.snd q01 ud.2):= (_fse (Equiv.punitProd _) _ _ (fun _=>rfl)).symm
  have h6:o (push Prod.snd q10)=o (fun ud:Unit×(B₂×C₁)=>push Prod.snd q10 ud.2):= (_fse (Equiv.punitProd _) _ _ (fun _=>rfl)).symm
  have h7:o (push Prod.snd q11)=o (fun ud:Unit×(B₂×C₂)=>push Prod.snd q11 ud.2):= (_fse (Equiv.punitProd _) _ _ (fun _=>rfl)).symm
  have h8:o (push Prod.snd q)=o (fun ud:Unit×((B₁ ⊕ B₂)×(C₁ ⊕ C₂))=>push Prod.snd q ud.2):= (_fse (Equiv.punitProd _) _ _ (fun _=>rfl)).symm
  rw [h8,h3,h5,h6,h7]
  convert h4 using 2
  funext ⟨⟨⟩,bc⟩;exact h0 bc
 have h:=x6 i j k r t v
 dsimp only at h
 dsimp [z9]
 rw [h1,h2,h,x,y,z]
 ring
def ql {U W D:Type*} (r:(W×U)×D->G):U×D×W->G:= fun t=>r ((t.2.2,t.1),t.2.1)
lemma wr {U W D:Type*} [FT U] [FT W] [FT D] (r:(W×U)×D->G) : zl (ql r)=z9 r-z9 (push (fun t:(W×U)×D=>(t.1.1,t.2)) r):=by
 dsimp [zl,z9]
 let e:((W×U)×D) ≃ (U×D×W):=
  { toFun:=fun t=>(t.1.2,t.2,t.1.1)
    invFun:=fun t=>((t.2.2,t.1),t.2.1)
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl }
 have a:ql r=push e r:=(by funext t;rw [zb];rfl);have b:o (ql r)=o r:=by rw [a,qa]
 have h:o (push (fun t:U×D×W=>(t.1,t.2.2)) (ql r))=o (push Prod.fst r):=by
  rw [a,T];have:push ((fun t:U×D×W=>(t.1,t.2.2)) ∘ e) r = push (_epc W U) (push Prod.fst r):=(by rw [T];rfl);rw [this,qa]
 have i:o (push (fun t:U×D×W=>(t.2.1,t.2.2)) (ql r)) = o (push (fun t:(W×U)×D=>(t.1.1,t.2)) r):=by
  rw [a,T];have:push ((fun t:U×D×W=>(t.2.1,t.2.2)) ∘ e) r = push (_epc W D) (push (fun t:(W×U)×D=>(t.1.1,t.2)) r):=(by rw [T];rfl);rw [this,qa]
 have j:push (fun t:U×D×W=>t.2.2) (ql r) = push Prod.fst (push (fun t:(W×U)×D=>(t.1.1,t.2)) r):=by
  rw [a,T,T];rfl
 have k:push Prod.snd (push (fun t:(W×U)×D=>(t.1.1,t.2)) r)=push Prod.snd r:=by
  rw [T];rfl
 rw [b,h,i,j,k];ring
lemma qad {U W D:Type*} [FT U] [FT W] [FT D] (r:(W×U)×D->G) (w:W) (d:D) : push (fun t:(W×U)×D=>(t.1.1,t.2)) r (w,d)=∑ u:U,r ((w,u),d):=by
 classical
 simp only [push,_sp];rw [_ss w]
 · refine _sr (fun u _=>?_)
   rw [_ss d]
   · simp
   · intro d' _ hne;have:(w,d')≠(w,d):=fun heq=>hne (Prod.mk.inj heq).2;simp [this]
   · exact _nu
 · intro w' _ hne;refine _sz (fun u _=>_sz (fun d' _=>?_))
   have:(w',d')≠(w,d):=fun heq=>hne (Prod.mk.inj heq).1;simp [this]
 · exact _nu
lemma qa0 {U W B₁ B₂ C₁ C₂:Type*} [FT U] [FT W] [FT B₁] [FT B₂] [FT C₁] [FT C₂] {a:G} (r:0<=a) (v:a<=1) {q00:(W×U)×(B₁×C₁)->G} (x:qf q00) {q01:(W×U)×(B₁×C₂)->G} (y:qf q01) {q10:(W×U)×(B₂×C₁)->G} (z:qf q10) {q11:(W×U)×(B₂×C₂)->G} (h0:qf q11) (h3:push Prod.fst q01=push Prod.fst q00) (h4:push Prod.fst q10=push Prod.fst q00) (h5:push Prod.fst q11=push Prod.fst q00) :
  let q:(W×U)×((B₁ ⊕ B₂)×(C₁ ⊕ C₂))->G:=fun abc=>
   match abc.2 with
   | (Sum.inl b₁,Sum.inl c₁)=>a*a*q00 (abc.1,(b₁,c₁))
   | (Sum.inl b₁,Sum.inr c₂)=>a*(1-a)*q01 (abc.1,(b₁,c₂))
   | (Sum.inr b₂,Sum.inl c₁)=>(1-a)*a*q10 (abc.1,(b₂,c₁))
   | (Sum.inr b₂,Sum.inr c₂)=>(1-a)*(1-a)*q11 (abc.1,(b₂,c₂))
  zl (ql q) = a*a*zl (ql q00)+a*(1-a)*zl (ql q01) +(1-a)*a*zl (ql q10)+(1-a)*(1-a)*zl (ql q11):=by
 intro q
 rw [wr q,wr q00,wr q01,wr q10,wr q11]
 have h1:=jv r v x y z h0 h3 h4 h5
 let e:=push (fun t:(W×U)×(B₁×C₁)=>(t.1.1,t.2)) q00
 let i:=push (fun t:(W×U)×(B₁×C₂)=>(t.1.1,t.2)) q01
 let j:=push (fun t:(W×U)×(B₂×C₁)=>(t.1.1,t.2)) q10
 let k:=push (fun t:(W×U)×(B₂×C₂)=>(t.1.1,t.2)) q11
 have h6:push Prod.fst i=push Prod.fst e:=by
  dsimp [i,e];rw [T,T]
  have:push (Prod.fst ∘ fun t:(W×U)×(B₁×C₂)=>(t.1.1,t.2)) q01 = push Prod.fst (push Prod.fst q01):=by rw [T];rfl
  have h':push (Prod.fst ∘ fun t:(W×U)×(B₁×C₁)=>(t.1.1,t.2)) q00 = push Prod.fst (push Prod.fst q00):=by rw [T];rfl
  rw [this,h',h3]
 have h7:push Prod.fst j=push Prod.fst e:=by
  dsimp [j,e];rw [T,T]
  have:push (Prod.fst ∘ fun t:(W×U)×(B₂×C₁)=>(t.1.1,t.2)) q10 = push Prod.fst (push Prod.fst q10):=by rw [T];rfl
  have h':push (Prod.fst ∘ fun t:(W×U)×(B₁×C₁)=>(t.1.1,t.2)) q00 = push Prod.fst (push Prod.fst q00):=by rw [T];rfl
  rw [this,h',h4]
 have h8:push Prod.fst k=push Prod.fst e:=by
  dsimp [k,e];rw [T,T]
  have:push (Prod.fst ∘ fun t:(W×U)×(B₂×C₂)=>(t.1.1,t.2)) q11 = push Prod.fst (push Prod.fst q11):=by rw [T];rfl
  have h':push (Prod.fst ∘ fun t:(W×U)×(B₁×C₁)=>(t.1.1,t.2)) q00 = push Prod.fst (push Prod.fst q00):=by rw [T];rfl
  rw [this,h',h5]
 have h2:=jv r v (qk x) (qk y) (qk z) (qk h0) h6 h7 h8
 have h9:push (fun t:(W×U)×((B₁ ⊕ B₂)×(C₁ ⊕ C₂))=>(t.1.1,t.2)) q = fun wbc=> match wbc.2 with
   | (Sum.inl b₁,Sum.inl c₁)=>a*a*e (wbc.1,(b₁,c₁))
   | (Sum.inl b₁,Sum.inr c₂)=>a*(1-a)*i (wbc.1,(b₁,c₂))
   | (Sum.inr b₂,Sum.inl c₁)=>(1-a)*a*j (wbc.1,(b₂,c₁))
   | (Sum.inr b₂,Sum.inr c₂)=>(1-a)*(1-a)*k (wbc.1,(b₂,c₂)):=by
  funext ⟨w,b,c⟩
  rcases b with b₁ | b₂ <;> rcases c with c₁ | c₂ <;> (dsimp only [e,i,j,k];rw [qad,qad];dsimp [q];rw [_ms])
 dsimp only at h1 h2
 rw [h9]
 have g0:z9 (fun wbc:W×((B₁ ⊕ B₂)×(C₁ ⊕ C₂))=> match wbc.2 with
   | (Sum.inl b₁,Sum.inl c₁)=>a*a*e (wbc.1,(b₁,c₁))
   | (Sum.inl b₁,Sum.inr c₂)=>a*(1-a)*i (wbc.1,(b₁,c₂))
   | (Sum.inr b₂,Sum.inl c₁)=>(1-a)*a*j (wbc.1,(b₂,c₁))
   | (Sum.inr b₂,Sum.inr c₂)=>(1-a)*(1-a)*k (wbc.1,(b₂,c₂))) =
   a*a*z9 e+a*(1-a)*z9 i +
   (1-a)*a*z9 j+(1-a)*(1-a)*z9 k:=h2
 rw [h1,g0];ring
lemma qbx {N:ℕ} (hN:1<=N) {p:O->G} (hp:qf p) :
  let q:Fin N×Fin (N+1)->G:=
    push (fun xk:O×Fin N=>(xk.2,g0 N xk)) (fun xk=>p xk.1/(N:G))
  z9 q=p 0*log (N:G):=by
 classical
 intro q
 have b:(0:G)<(N:G):=Nat.cast_pos.mpr hN
 have a:(N:G)≠0:=_ng b
 have t:p 0+p 1+p 2=1:=by
  have:=hp.2;rw [_f3] at this;exact this
 have e:∀ k:Fin N,q (k,0)=(1-p 0)/(N:G):=by
  intro k;simp only [q,push,_sp]
  rw [_f3]
  have i:∑ j:Fin N,(if (j,g0 N (0,j))=(k,0) then p 0/(N:G) else 0)=0:= _sz (fun j _=> by
      have:(j,g0 N (0,j))≠(k,0):=fun heq=>Fin.succ_ne_zero j (Prod.mk.inj heq).2;rw [if_neg this])
  have r:∑ j:Fin N,(if (j,g0 N (1,j))=(k,0) then p 1/(N:G) else 0)=p 1/(N:G):=by
    rw [_ss k]
    · simp [g0]
    · intro j _ hne;have:(j,g0 N (1,j))≠(k,0):=fun heq=>hne (Prod.mk.inj heq).1;rw [if_neg this]
    · exact _nu
  have y:∑ j:Fin N,(if (j,g0 N (2,j))=(k,0) then p 2/(N:G) else 0)=p 2/(N:G):=by
    rw [_ss k]
    · simp [g0]
    · intro j _ hne;have:(j,g0 N (2,j))≠(k,0):=fun heq=>hne (Prod.mk.inj heq).1;rw [if_neg this]
    · exact _nu
  rw [i,r,y];field_simp [a];linarith
 have h:∀ (k j:Fin N),q (k,j.succ)=if j=k then p 0/(N:G) else 0:=by
  intro k j;simp only [q,push,_sp]
  rw [_f3]
  have r:∑ m:Fin N,(if (m,g0 N (1,m))=(k,j.succ) then p 1/(N:G) else 0)=0:= _sz (fun m _=> by
      have:(m,g0 N (1,m))≠(k,j.succ):=fun heq=>(Fin.succ_ne_zero j).symm (Prod.mk.inj heq).2;rw [if_neg this])
  have y:∑ m:Fin N,(if (m,g0 N (2,m))=(k,j.succ) then p 2/(N:G) else 0)=0:= _sz (fun m _=> by
      have:(m,g0 N (2,m))≠(k,j.succ):=fun heq=>(Fin.succ_ne_zero j).symm (Prod.mk.inj heq).2;rw [if_neg this])
  rw [r,y,_az,_az]
  by_cases hjk:j=k
  · subst hjk;rw [if_pos rfl,_ss j]
    · simp [g0]
    · intro m _ hne;have:(m,g0 N (0,m))≠(j,j.succ):=fun heq=>hne (Prod.mk.inj heq).1;rw [if_neg this]
    · exact _nu
  · rw [if_neg hjk];refine _sz (fun m _=>?_)
    have:(m,g0 N (0,m))≠(k,j.succ):=fun heq=> by
      have z:m=k:=(Prod.mk.inj heq).1;have h3:m=j:=Fin.succ_inj.mp (Prod.mk.inj heq).2;exact hjk (h3.symm.trans z)
    rw [if_neg this]
 have h4:o (push Prod.fst q)=log (N:G):=by
  have v:∀ k:Fin N,push Prod.fst q k=1/(N:G):=by
    intro k;dsimp [push];rw [_sp,_ss k]
    · simp only [↓reduceIte];rw [Fin.sum_univ_succ,e k];simp_rw [h k];rw [Finset.sum_ite_eq'];simp only [_mu,↓reduceIte];field_simp [a];ring
    · intro k' _ hne;refine _sz (fun _ _=> by simp [hne])
    · exact _nu
  dsimp [o];simp_rw [v,negMulLog]
  rw [_sct,_cu,_cf,nsmul_eq_mul,one_div,Real.log_inv]
  field_simp [a]
 have h5:o (push Prod.snd q)=zn (p 0)+p 0*log (N:G):=by
  have i:push Prod.snd q 0=1-p 0:=by
    dsimp [push];rw [_sp]
    trans ∑ k:Fin N,q (k,0)
    · refine _sr (fun k _=>?_)
      rw [_ss 0]
      · simp
      · intro s _ hne;simp [hne]
      · exact _nu
    · simp_rw [e];rw [_sct,_cu,_cf,nsmul_eq_mul];field_simp [a]
  have hs:∀ j:Fin N,push Prod.snd q j.succ=p 0/(N:G):=by
    intro j;dsimp [push];rw [_sp]
    trans ∑ k:Fin N,q (k,j.succ)
    · refine _sr (fun k _=>?_)
      rw [_ss j.succ]
      · simp
      · intro s _ hne;simp [hne]
      · exact _nu
    · simp_rw [h];rw [Finset.sum_ite_eq];simp
  dsimp [o];rw [Fin.sum_univ_succ,i];simp_rw [hs]
  rw [_sct,_cu,_cf,nsmul_eq_mul]
  dsimp [zn,negMulLog]
  by_cases hp0:p 0=0
  · simp [hp0]
  · rw [_ld hp0 a];field_simp [a];ring
 have x:o q=zn (p 0)+log (N:G):=by
  dsimp [o];rw [_sp]
  trans ∑ k:Fin N,(negMulLog ((1-p 0)/(N:G))+negMulLog (p 0/(N:G)))
  · refine _sr (fun k _=>?_)
    rw [Fin.sum_univ_succ,e k];congr 1;simp_rw [h k];rw [_ss k]
    · simp
    · intro j _ hne;simp [hne]
    · exact _nu
  · rw [_sct,_cu,_cf,nsmul_eq_mul];dsimp [zn,negMulLog]
    have hA:(N:G) * -((1-p 0)/(N:G)*log ((1-p 0)/(N:G))) = -((1-p 0)*log (1-p 0))+(1-p 0)*log (N:G):=by
      by_cases r:1-p 0=0
      · simp [r]
      · rw [_ld r a];field_simp [a];ring
    have hB:(N:G) * -(p 0/(N:G)*log (p 0/(N:G))) = -(p 0*log (p 0))+p 0*log (N:G):=by
      by_cases i:p 0=0
      · simp [i]
      · rw [_ld i a];field_simp [a];ring
    linarith
 dsimp [z9];linarith
lemma qco {N:ℕ} (hN:1<=N) {a:O×O->G} (g1:qf a) :
  let q:(Fin N×Fin N)×(Fin (N+1)×Fin (N+1))->G:=
    push (fun t:(O×O)×(Fin N×Fin N)=>
      (t.2,(g0 N (t.1.1,t.2.1),g0 N (t.1.2,t.2.2))))
      (fun t=>a t.1/((N:G)*(N:G)))
  (push Prod.fst a 0+push Prod.snd a 0)*log (N:G)-log 4<=z9 q:=by
 classical
 intro q
 have h8:(0:G)<(N:G):=Nat.cast_pos.mpr hN
 have h3:(N:G)≠0:=_ng h8
 have i:(0:G)<(N:G)*(N:G):=mul_pos h8 h8
 have h9:(N:G)*(N:G)≠0:=_ng i
 let y:(Fin (N+1)×Fin (N+1))×(O×O)->G:=
  push (fun t:(O×O)×(Fin N×Fin N)=>
    ((g0 N (t.1.1,t.2.1),g0 N (t.1.2,t.2.2)),t.1))
    (fun t=>a t.1/((N:G)*(N:G)))
 have h5:qf y:=by
  refine qk ⟨fun t=>_dn (g1.1 _) (_lo i),?_⟩
  rw [_sp]
  trans ∑ x:O×O,a x
  · refine _sr (fun x _=>?_)
    dsimp only;rw [_sct,_cu,Fintype.card_prod,_cf,nsmul_eq_mul];push_cast;field_simp [h9]
  · exact g1.2
 have k3:0<=z9 y:=kh h5
 have u1:=zf (p:=y) h5.1
 have u2:push Prod.fst y=push Prod.snd q:=by
  dsimp [y,q];rw [T,T];rfl
 have h6:push Prod.snd y=a:=by
  dsimp [y];rw [T];funext x12
  dsimp [push];rw [_sp,_ss x12]
  · simp only [↓reduceIte];rw [_sct,_cu,Fintype.card_prod,_cf,nsmul_eq_mul];push_cast;field_simp [h9]
  · intro x' _ h4;refine _sz (fun _ _=> by simp [h4])
  · exact _nu
 have g2:∀ x12:O×O,a x12≠0-> o (fun s12=>y (s12,x12)/a x12) = (if x12.1=0 then log (N:G) else 0)+(if x12.2=0 then log (N:G) else 0):=by
  intro ⟨x1,x2⟩ hx
  have e0:∀ s1 s2:Fin (N+1),y ((s1,s2),(x1,x2))/a (x1,x2) = (∑ k1:Fin N,if g0 N (x1,k1)=s1 then (1:G)/(N:G) else 0) *(∑ k2:Fin N,if g0 N (x2,k2)=s2 then (1:G)/(N:G) else 0):=by
    intro s1 s2;simp only [y,push,_sp];rw [_ss x1]
    · rw [_ss x2]
      · rw [_sm]
        trans (∑ k1:Fin N,∑ k2:Fin N,
            if g0 N (x1,k1)=s1/\g0 N (x2,k2)=s2 then a (x1,x2)/((N:G)*(N:G)) else 0)/a (x1,x2)
        · congr 1;refine _sr (fun k1 _=>_sr (fun k2 _=> by
            by_cases h1:g0 N (x1,k1)=s1 <;> by_cases h2:g0 N (x2,k2)=s2 <;> simp [h1,h2]))
        · simp_rw [_sd]
          refine _sr (fun k1 _=>?_)
          rw [_ms]
          refine _sr (fun k2 _=>?_)
          by_cases h1:g0 N (x1,k1)=s1 <;> by_cases h2:g0 N (x2,k2)=s2 <;>
            simp [h1,h2]
          field_simp [hx,h3]
      · intro x2' _ h4;refine _sz (fun k1 _=>_sz (fun k2 _=>?_))
        have:((g0 N (x1,k1),g0 N (x2',k2)),(x1,x2'))≠((s1,s2),(x1,x2)):= fun heq=>h4 (Prod.mk.inj (Prod.mk.inj heq).2).2;rw [if_neg this]
      · exact _nu
    · intro x1' _ h4;refine _sz (fun x2' _=>_sz (fun k1 _=>_sz (fun k2 _=>?_)))
      have:((g0 N (x1',k1),g0 N (x2',k2)),(x1',x2'))≠((s1,s2),(x1,x2)):= fun heq=>h4 (Prod.mk.inj (Prod.mk.inj heq).2).1;rw [if_neg this]
    · exact _nu
  let r1:Fin (N+1)->G:=fun s=> ∑ k:Fin N,if g0 N (x1,k)=s then (1:G)/(N:G) else 0
  let r2:Fin (N+1)->G:=fun s=> ∑ k:Fin N,if g0 N (x2,k)=s then (1:G)/(N:G) else 0
  have u0:∀ (x:O),
      let r:Fin (N+1)->G:=fun s=> ∑ k:Fin N,if g0 N (x,k)=s then (1:G)/(N:G) else 0
      qf r/\o r=if x=0 then log (N:G) else 0:=by
    intro x r
    fin_cases x
    ·
      have g3:r 0=0:=_sz (fun k _=> by simp [g0,Fin.succ_ne_zero])
      have g4:∀ k:Fin N,r k.succ=1/(N:G):=fun k=> by
        dsimp [r];rw [_ss k]
        · simp [g0]
        · intro j _ h4;simp [g0,Fin.succ_inj,h4]
        · exact _nu
      refine ⟨⟨fun s=>_sn (fun _ _=> by split_ifs <;> positivity),?_⟩,?_⟩
      · rw [Fin.sum_univ_succ,g3,zero_add];simp_rw [g4];rw [_sct,_cu,_cf,nsmul_eq_mul];field_simp [h3]
      · dsimp [o];rw [Fin.sum_univ_succ,g3,Real.negMulLog_zero,zero_add];simp_rw [g4,negMulLog];rw [_sct,_cu,_cf,nsmul_eq_mul,one_div,Real.log_inv];simp;field_simp [h3]
    ·
      have g3:r 0=1:=by
        dsimp [r];simp only [g0,↓reduceIte,_sct,_cu,_cf,nsmul_eq_mul];field_simp [h3]
      have g4:∀ k:Fin N,r k.succ=0:=fun k=>
        _sz (fun j _=> by
          have h4:g0 N (⟨1,by omega⟩,j)≠k.succ:=(Fin.succ_ne_zero k).symm
          exact if_neg h4)
      refine ⟨⟨fun s=>_sn (fun _ _=> by split_ifs <;> positivity),?_⟩,?_⟩
      · rw [Fin.sum_univ_succ,g3];simp [g4]
      · dsimp [o];rw [Fin.sum_univ_succ,g3];simp [g4]
    ·
      have g3:r 0=1:=by
        dsimp [r];simp only [g0,↓reduceIte,_sct,_cu,_cf,nsmul_eq_mul];field_simp [h3]
      have g4:∀ k:Fin N,r k.succ=0:=fun k=>
        _sz (fun j _=> by
          have h4:g0 N (⟨2,by omega⟩,j)≠k.succ:=(Fin.succ_ne_zero k).symm
          exact if_neg h4)
      refine ⟨⟨fun s=>_sn (fun _ _=> by split_ifs <;> positivity),?_⟩,?_⟩
      · rw [Fin.sum_univ_succ,g3];simp [g4]
      · dsimp [o];rw [Fin.sum_univ_succ,g3];simp [g4]
  obtain ⟨g7,u7⟩:=u0 x1
  obtain ⟨g8,u8⟩:=u0 x2
  have g9:o (fun s12:Fin (N+1)×Fin (N+1)=>r1 s12.1*r2 s12.2)=o r1+o r2:=by
    dsimp [o];rw [_sp]
    trans ∑ s1:Fin (N+1),(r1 s1*o r2+negMulLog (r1 s1))
    · refine _sr (fun s1 _=>?_)
      change o (fun s2=>r1 s1*r2 s2)=_
      rw [js (g7.1 s1) g8.1,g8.2,_om]
    · rw [_sa,← _sm,g7.2,_om];dsimp [o];ring
  have e1:(fun s12=>y (s12,(x1,x2))/a (x1,x2))=fun s12=>r1 s12.1*r2 s12.2:=
    funext fun ⟨s1,s2⟩=>e0 s1 s2
  rw [e1,g9,u7,u8]
 have e8:(push Prod.fst a 0+push Prod.snd a 0)*log (N:G)<=o (push Prod.snd q):=by
  have a5:∑ x12:O×O,a x12*o (fun s12=>y (s12,x12)/a x12) = (push Prod.fst a 0+push Prod.snd a 0)*log (N:G):=by
    trans ∑ x12:O×O,(if x12.1=0 then a x12*log (N:G) else 0) +∑ x12:O×O,(if x12.2=0 then a x12*log (N:G) else 0)
    · rw [← _sa]
      refine _sr (fun x12 _=>?_)
      by_cases hx:a x12=0
      · simp [hx]
      · rw [g2 x12 hx];split_ifs <;> ring
    · rw [add_mul];congr 1
      · dsimp [push];rw [_sm]
        refine _sr (fun x12 _=> by split_ifs <;> ring)
      · dsimp [push];rw [_sm]
        refine _sr (fun x12 _=> by split_ifs <;> ring)
  dsimp [z9] at k3
  rw [u2,h6] at k3
  rw [h6] at u1
  linarith
 have v3:o q-o (push Prod.fst q)<=log 4:=by
  let q':(Fin (N+1)×Fin (N+1))×(Fin N×Fin N)->G:=push (_epc _ _) q
  have u3:o q'=o q:=qa _ q
  have g5:push Prod.snd q'=push Prod.fst q:=by dsimp [q'];rw [T];rfl
  have u4:=zf (p:=q') (qe (qe (fun _=>_dn (g1.1 _) (_lo i))))
  rw [u3,g5] at u4
  have z:qf q:=by
    refine qk ⟨fun t=>_dn (g1.1 _) (_lo i),?_⟩
    rw [_sp]
    trans ∑ x:O×O,a x
    · refine _sr (fun x _=>?_)
      dsimp only;rw [_sct,_cu,Fintype.card_prod,_cf,nsmul_eq_mul];push_cast;field_simp [h9]
    · exact g1.2
  have k0:∀ k12:Fin N×Fin N,push Prod.fst q k12≠0-> o (fun s12=>q' (s12,k12)/push Prod.fst q k12)<=log 4:=by
    intro ⟨k1,k2⟩ hk;have u9:0<push Prod.fst q (k1,k2):=_lln (qe z.1 _) (Ne.symm hk)
    let e:Bool×Bool->Fin (N+1)×Fin (N+1):=
      fun b=>(if b.1 then k1.succ else 0,if b.2 then k2.succ else 0)
    have v:Function.Injective e:=by
      intro ⟨a1,a2⟩ ⟨b1,b2⟩ heq;have h1:=(Prod.mk.inj heq).1;have h2:=(Prod.mk.inj heq).2
      have e9:a1=b1:=by
        cases a1 <;> cases b1 <;> dsimp [e] at h1
        · rfl
        · exact _ab h1.symm (Fin.succ_ne_zero k1)
        · exact _ab h1 (Fin.succ_ne_zero k1)
        · rfl
      have a0:a2=b2:=by
        cases a2 <;> cases b2 <;> dsimp [e] at h2
        · rfl
        · exact _ab h2.symm (Fin.succ_ne_zero k2)
        · exact _ab h2 (Fin.succ_ne_zero k2)
        · rfl
      rw [e9,a0]
    let r:Bool×Bool->G:=fun b=>q' (e b,(k1,k2))/push Prod.fst q (k1,k2)
    have h7:∀ s12:Fin (N+1)×Fin (N+1),(∀ b:Bool×Bool,e b≠s12)-> q' (s12,(k1,k2))=0:=by
      intro ⟨s1,s2⟩ g6;have e2:=zb (_epc (Fin N×Fin N) (Fin (N+1)×Fin (N+1))) q ((s1,s2),(k1,k2))
      change q' ((s1,s2),(k1,k2))=0
      rw [show q' ((s1,s2),(k1,k2))=q ((k1,k2),(s1,s2)) from e2];dsimp [q,push]
      refine _sz (fun t _=>?_)
      split_ifs with h
      · exfalso
        have e3:t.2.1=k1:=(Prod.mk.inj (Prod.mk.inj h).1).1;have e4:t.2.2=k2:=(Prod.mk.inj (Prod.mk.inj h).1).2;have a3:g0 N (t.1.1,k1)=s1:=(by rw [← e3];exact (Prod.mk.inj (Prod.mk.inj h).2).1);have a4:g0 N (t.1.2,k2)=s2:=(by rw [← e4];exact (Prod.mk.inj (Prod.mk.inj h).2).2);apply g6 (decide (t.1.1=0),decide (t.1.2=0))
        apply Prod.ext
        · dsimp only [e];rw [← a3];have hg:∀ x:O,g0 N (x,k1)=if x=0 then k1.succ else 0:=fun x=> by fin_cases x <;> rfl
          rw [hg];by_cases h0:t.1.1=0 <;> simp [h0]
        · dsimp only [e];rw [← a4];have hg:∀ x:O,g0 N (x,k2)=if x=0 then k2.succ else 0:=fun x=> by fin_cases x <;> rfl
          rw [hg];by_cases h0:t.1.2=0 <;> simp [h0]
      · rfl
    have v0:∑ b:Bool×Bool,r b=1:=by
      have e5:∑ s12:Fin (N+1)×Fin (N+1),q' (s12,(k1,k2))/push Prod.fst q (k1,k2)=1:=by
        rw [← _sd]
        have hs:∑ s12:Fin (N+1)×Fin (N+1),q' (s12,(k1,k2))=push Prod.fst q (k1,k2):=by
          rw [← g5,wm]
        rw [hs,_ds hk]
      rw [← e5];have u5:∑ b:Bool×Bool,r b = ∑ s12 ∈ Finset.univ.image e,q' (s12,(k1,k2))/push Prod.fst q (k1,k2):= (Finset.sum_image (f:=fun s12=>q' (s12,(k1,k2))/push Prod.fst q (k1,k2)) (fun b1 _ b2 _ h=>v h)).symm;rw [u5]
      refine Finset.sum_subset (Finset.subset_univ _) (fun s12 _ hnot=>?_)
      have g6:∀ b,e b≠s12:=fun b heq=>hnot (Finset.mem_image.mpr ⟨b,_mu b,heq⟩);rw [h7 s12 g6,zero_div]
    have u6:o (fun s12=>q' (s12,(k1,k2))/push Prod.fst q (k1,k2))=o r:=by
      dsimp [o];have u5:∑ b:Bool×Bool,negMulLog (r b) = ∑ s12 ∈ Finset.univ.image e,negMulLog (q' (s12,(k1,k2))/push Prod.fst q (k1,k2)):= (Finset.sum_image (f:=fun s12=>negMulLog (q' (s12,(k1,k2))/push Prod.fst q (k1,k2))) (fun b1 _ b2 _ h=>v h)).symm;rw [u5];symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun s12 _ hnot=>?_)
      have g6:∀ b,e b≠s12:=fun b heq=>hnot (Finset.mem_image.mpr ⟨b,_mu b,heq⟩);rw [h7 s12 g6,zero_div,Real.negMulLog_zero]
    have v1:qf r:=⟨fun b=>_dn (qe z.1 _) (_lo u9),v0⟩;rw [u6];have e6:=ju v1;have v2:(Fintype.card (Bool×Bool):G)=4:=(by norm_num);rw [v2] at e6;exact e6
  have e7:∑ k12:Fin N×Fin N,push Prod.fst q k12 *o (fun s12=>q' (s12,k12)/push Prod.fst q k12)<=log 4:=by
    calc
      (∑ k12:Fin N×Fin N,push Prod.fst q k12*o (fun s12=>q' (s12,k12)/push Prod.fst q k12)) ≤ ∑ k12:Fin N×Fin N,push Prod.fst q k12*log 4:=by
          refine _sl (fun k12 _=>?_)
          by_cases hk:push Prod.fst q k12=0
          · simp [hk]
          · exact _ml (k0 k12 hk) (qe z.1 _)
      _ = (∑ k12:Fin N×Fin N,push Prod.fst q k12)*log 4:=(_sm _ _ _).symm
      _ = log 4:=by rw [(qk z).2,_om]
  linarith
 dsimp [z9];linarith
lemma wt {A K:Type*} [FT A] [FT K] [Nonempty K] {r:A->G} (hr:qf r) : o (fun ak:A×K=>r ak.1/(Fintype.card K:G))=o r+log (Fintype.card K:G):=by
 have b:(0:G)<(Fintype.card K:G):=Nat.cast_pos.mpr Fintype.card_pos;have e:(Fintype.card K:G)≠0:=_ng b
 change ∑ ak:A×K,negMulLog (r ak.1/(Fintype.card K:G))=_
 rw [_sp,_cm]
 trans ∑ _k:K,((1/(Fintype.card K:G))*o r+negMulLog (1/(Fintype.card K:G)))
 · refine _sr (fun _k _=>?_)
   have i:(fun a:A=>r a/(Fintype.card K:G))=fun a=>(1/(Fintype.card K:G))*r a:=by
    funext a;ring
   have h:=js (c:=1/(Fintype.card K:G)) (by positivity) hr.1
   rw [hr.2,_om] at h
   change o (fun a:A=>r a/(Fintype.card K:G))=_
   rw [i,h]
 · rw [_sct,_cu,nsmul_eq_mul];dsimp [negMulLog];rw [one_div,Real.log_inv];field_simp [e]
lemma qa1 {A K B:Type*} [FT A] [FT K] [FT B] [Nonempty K] {r:A×B->G} (hr:qf r) : z9 (fun akb:(A×K)×B=>r (akb.1.1,akb.2)/(Fintype.card K:G))=z9 r:=by
 have h:(0:G)<(Fintype.card K:G):=Nat.cast_pos.mpr Fintype.card_pos;have j:(Fintype.card K:G)≠0:=_ng h
 let q:(A×K)×B->G:=fun akb=>r (akb.1.1,akb.2)/(Fintype.card K:G)
 have x:push Prod.fst q=fun ak:A×K=>push Prod.fst r ak.1/(Fintype.card K:G):=by
  funext ⟨a,k⟩;rw [zh,zh,_sd]
 have y:push Prod.snd q=push Prod.snd r:=by
  funext b;rw [wm,wm,_sp]
  refine _sr (fun a _=>?_)
  dsimp [q];rw [_sct,_cu,nsmul_eq_mul];field_simp [j]
 have i:o q=o r+log (Fintype.card K:G):=by
  let e:((A×K)×B) ≃ ((A×B)×K):=
   { toFun:=fun t=>((t.1.1,t.2),t.1.2)
     invFun:=fun t=>((t.1.1,t.2),t.1.2)
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl }
  have v:o q=o (fun abk:(A×B)×K=>r abk.1/(Fintype.card K:G)):= _fse e _ _ (fun _=>rfl);rw [v,wt hr]
 dsimp [z9];rw [x,y,i,wt (qk hr)];ring
lemma xg {U V W K:Type*} [FT U] [FT V] [FT W] [FT K] [Nonempty K] {r:U×V×W->G} (hr:qf r) : zl (fun uvwk:U×V×(W×K)=>r (uvwk.1,uvwk.2.1,uvwk.2.2.1)/(Fintype.card K:G))=zl r:=by
 let q:U×V×(W×K)->G:=fun t=>r (t.1,t.2.1,t.2.2.1)/(Fintype.card K:G)
 have i:o (push (fun t:U×V×(W×K)=>(t.1,t.2.2)) q) = o (push (fun t:U×V×W=>(t.1,t.2.2)) r)+log (Fintype.card K:G):=by
  let e:(U×(W×K)) ≃ ((U×W)×K):=(Equiv.prodAssoc U W K).symm
  have a:push (fun t:U×V×(W×K)=>(t.1,t.2.2)) q = fun uwk=>push (fun t:U×V×W=>(t.1,t.2.2)) r (uwk.1,uwk.2.1)/(Fintype.card K:G):=by
   classical
   funext ⟨u,w,k⟩;simp only [push,_sp];rw [_ss u]
   · rw [_ss u]
     · rw [_sd];refine _sr (fun v _=>?_)
       rw [_ss w]
       · rw [_ss k]
         · simp [q]
         · intro k' _ hne;have:(u,(w,k'))≠(u,(w,k)):=fun h=>hne (Prod.mk.inj (Prod.mk.inj h).2).2;simp [this]
         · exact _nu
       · intro w' _ hne;refine _sz (fun k' _=>?_)
         have:(u,(w',k'))≠(u,(w,k)):=fun h=>hne (Prod.mk.inj (Prod.mk.inj h).2).1;simp [this]
       · exact _nu
     · intro u' _ hne;refine _sz (fun v _=>_sz (fun w' _=>?_))
       have:(u',w')≠(u,w):=fun h=>hne (Prod.mk.inj h).1;simp [this]
     · exact _nu
   · intro u' _ hne;refine _sz (fun v _=>_sz (fun w' _=>_sz (fun k' _=>?_)))
     have:(u',(w',k'))≠(u,(w,k)):=fun h=>hne (Prod.mk.inj h).1;simp [this]
   · exact _nu
  rw [a];have b:o (fun uwk:U×(W×K)=>push (fun t:U×V×W=>(t.1,t.2.2)) r (uwk.1,uwk.2.1)/(Fintype.card K:G)) = o (fun t:(U×W)×K=>push (fun s:U×V×W=>(s.1,s.2.2)) r t.1/(Fintype.card K:G)):= _fse e _ _ (fun _=>rfl);rw [b,wt (qk hr)]
 have j:o (push (fun t:U×V×(W×K)=>(t.2.1,t.2.2)) q) = o (push (fun t:U×V×W=>(t.2.1,t.2.2)) r)+log (Fintype.card K:G):=by
  let e:(V×(W×K)) ≃ ((V×W)×K):=(Equiv.prodAssoc V W K).symm
  have a:push (fun t:U×V×(W×K)=>(t.2.1,t.2.2)) q = fun vwk=>push (fun t:U×V×W=>(t.2.1,t.2.2)) r (vwk.1,vwk.2.1)/(Fintype.card K:G):=by
   classical
   funext ⟨v,w,k⟩;simp only [push,_sp];rw [_sd];refine _sr (fun u _=>?_)
   rw [_ss v]
   · rw [_ss v]
     · rw [_ss w]
       · rw [_ss k]
         · simp [q]
         · intro k' _ hne;have:(v,(w,k'))≠(v,(w,k)):=fun h=>hne (Prod.mk.inj (Prod.mk.inj h).2).2;simp [this]
         · exact _nu
       · intro w' _ hne;refine _sz (fun k' _=>?_)
         have:(v,(w',k'))≠(v,(w,k)):=fun h=>hne (Prod.mk.inj (Prod.mk.inj h).2).1;simp [this]
       · exact _nu
     · intro v' _ hne;refine _sz (fun w' _=>?_)
       have:(v',w')≠(v,w):=fun h=>hne (Prod.mk.inj h).1;simp [this]
     · exact _nu
   · intro v' _ hne;refine _sz (fun w' _=>_sz (fun k' _=>?_))
     have:(v',(w',k'))≠(v,(w,k)):=fun h=>hne (Prod.mk.inj h).1;simp [this]
   · exact _nu
  rw [a];have b:o (fun vwk:V×(W×K)=>push (fun t:U×V×W=>(t.2.1,t.2.2)) r (vwk.1,vwk.2.1)/(Fintype.card K:G)) = o (fun t:(V×W)×K=>push (fun s:U×V×W=>(s.2.1,s.2.2)) r t.1/(Fintype.card K:G)):= _fse e _ _ (fun _=>rfl);rw [b,wt (qk hr)]
 have x:o q=o r+log (Fintype.card K:G):=by
  let e:(U×V×(W×K)) ≃ ((U×V×W)×K):=
   { toFun:=fun t=>((t.1,t.2.1,t.2.2.1),t.2.2.2)
     invFun:=fun t=>(t.1.1,t.1.2.1,(t.1.2.2,t.2))
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl }
  have b:o q=o (fun t:(U×V×W)×K=>r t.1/(Fintype.card K:G)):= _fse e _ _ (fun _=>rfl);rw [b,wt hr]
 have y:o (push (fun t:U×V×(W×K)=>t.2.2) q) = o (push (fun t:U×V×W=>t.2.2) r)+log (Fintype.card K:G):=by
  have a:push (fun t:U×V×(W×K)=>t.2.2) q = fun wk:W×K=>push (fun t:U×V×W=>t.2.2) r wk.1/(Fintype.card K:G):=by
   classical
   funext ⟨w,k⟩;simp only [push,_sp];rw [_sd];refine _sr (fun u _=>?_)
   rw [_sd];refine _sr (fun v _=>?_)
   rw [_ss w]
   · rw [_ss k]
     · simp [q]
     · intro k' _ hne;have:(w,k')≠(w,k):=fun h=>hne (Prod.mk.inj h).2;simp [this]
     · exact _nu
   · intro w' _ hne;refine _sz (fun k' _=>?_)
     have:(w',k')≠(w,k):=fun h=>hne (Prod.mk.inj h).1;simp [this]
   · exact _nu
  rw [a,wt (qk hr)]
 dsimp [zl];rw [i,j,x,y];ring
theorem vv {W:O->O×O->G} (hW:IsBC W) {KY KZ:O->O->G} (g8:∀ x y,KY x y=∑ z:O,W x (y,z)) (k1:∀ x z,KZ x z=∑ y:O,W x (y,z)) (r:∀ x y,0<KY x y) (h8:∀ x y,KZ x y=KY (qu x) y) {a:O->G} (h9:∀ x,a (qu x)=a x) {B0:G} (g4:∀ (kU kV:ℕ) (R:Fin kU×Fin kV×O->G),qf R->qo KY KZ a R<=B0) {b:O->G} (v:qf b) (h0:0<b 0) (h3:0<b 1) (g9:b 1=b 2) {N:ℕ} (hN:1<=N) :
  let qY_s:=qb KY b
  let qZ_s:=qb KZ b
  let gx:O->G:=fun x=>
   -(1/2:G)*(∑ y:O,KY x y*log (qY_s y)) -
   (1/2:G)*(∑ y:O,KZ x y*log (qZ_s y))-a x
  let c:G:=gx 1-gx 0
  let DN:G:=log (N:G)-log (b 0)+log (1-b 0)
  0<c->0<DN->
  let lam:G:=DN/(DN+c)
  let C_nat:G:=lam*kc KY KZ a B0 b+(1-lam)*(zn (b 0)+b 0*log (N:G))
  ∀ (kQ kU kV:ℕ) (P:Fin kQ×Fin kU×Fin kV×(O×Fin N)->G),(∀ t,0<=P t)->(∑ t,P t=1)->
   let Ws:=qz W N lam
   let joint:(Fin kQ×Fin kU×Fin kV×(O×Fin N))×
    ((O ⊕ Fin (N+1))×(O ⊕ Fin (N+1)))->G:=fun z=>P z.1*Ws z.1.2.2.2 z.2
   let IQU_Y1:=mi (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) joint)
   let IQV_Y2:=mi (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) joint)
   let IU_Y1_Q:=cmi (push (fun z=>(z.1.2.1,z.2.1,z.1.1)) joint)
   let IV_Y2_Q:=cmi (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) joint)
   let IUV_Q:=cmi (push (fun t=>(t.2.1,t.2.2.1,t.1)) P)
   min (IQU_Y1+IV_Y2_Q-IUV_Q) (IU_Y1_Q+IQV_Y2-IUV_Q)<=C_nat/log 2:=by
 intro qY_s qZ_s gx c DN hc hDN lam C_nat kQ kU kV P hPnn hPsum Ws joint IQU_Y1 IQV_Y2 IU_Y1_Q IV_Y2_Q IUV_Q
 have hP:qf P:=⟨hPnn,hPsum⟩
 have g1:(0:G)<(N:G):=Nat.cast_pos.mpr hN
 have e:0<DN+c:=by linarith
 have h4:0<=lam:=_dn (_lo hDN) (_lo e)
 have g5:lam<=1:=(div_le_one e).mpr (by linarith)
 have g6:0<log 2:=_lp (by norm_num)
 have h5:min (IQU_Y1+IV_Y2_Q-IUV_Q) (IU_Y1_Q+IQV_Y2-IUV_Q)<= q8 Ws P/log 2:=by
  have h1:=min_le_left (IQU_Y1+IV_Y2_Q-IUV_Q) (IU_Y1_Q+IQV_Y2-IUV_Q)
  have h2:=min_le_right (IQU_Y1+IV_Y2_Q-IUV_Q) (IU_Y1_Q+IQV_Y2-IUV_Q)
  have k2:(IQU_Y1+IV_Y2_Q-IUV_Q+(IU_Y1_Q+IQV_Y2-IUV_Q))/2 = q8 Ws P/log 2:=by
   dsimp [IQU_Y1,IQV_Y2,IU_Y1_Q,IV_Y2_Q,IUV_Q,q8,joint]
   rw [z7,z7,zp,zp,zp]
   ring
  linarith
 refine _lt h5 (_dl ?_ (_lo g6))
 have k:=x4 hW h4 g5 hP
 dsimp only at k
 let PX:=push (fun t:Fin kQ×Fin kU×Fin kV×(O×Fin N)=>(t.1,t.2.1,t.2.2.1,t.2.2.2.1)) P
 have k0:qf PX:=qk hP
 have g7:q8 W PX<=kc KY KZ a B0 (push (fun t=>t.2.2.2) PX):=by
  have i:(fun x y=> ∑ z:O,W x (y,z))=KY:=funext fun x=>funext fun y=>(g8 x y).symm
  have j:(fun x z=> ∑ y:O,W x (y,z))=KZ:=funext fun x=>funext fun z=>(k1 x z).symm
  have h:=wc hW a B0 (fun R hR=> by rw [i,j];exact g4 kU kV R hR) k0
  dsimp only at h
  rw [i,j] at h
  exact h
 have h6:q8 (qp (g0 N)) P<= o (push (g0 N) (push (fun t:Fin kQ×Fin kU×Fin kV×(O×Fin N)=>t.2.2.2) P)):=by
  have h:=j8 (g0 N) hP
  rw [T];exact h
 have q:=qdq hN (qk (f:=fun t:Fin kQ×Fin kU×Fin kV×(O×Fin N)=>t.2.2.2) hP)
 have g2:push Prod.fst (push (fun t:Fin kQ×Fin kU×Fin kV×(O×Fin N)=>t.2.2.2) P) = push (fun t=>t.2.2.2) PX:=by
  dsimp [PX];rw [T,T];rfl
 rw [g2] at q
 have h7:∀ x:O,∑ y:O,KY x y=1:=fun x=> by
  simp_rw [g8];rw [← _sp];exact hW.2 x
 have g3:=xj (B0:=B0) r h7 h8 h9 v h0 h3 g9 g1 hc hDN (push (fun t=>t.2.2.2) PX) (qk k0)
 have h1:=_ml g7 h4
 have h2:=_ml (_lt h6 q) (by linarith:0<=1-lam)
 change q8 (qz W N lam) P<=C_nat
 rw [k]
 dsimp only [C_nat,lam,DN,c,gx,qY_s,qZ_s] at g3 ⊢
 linarith
def qm {X Y₁ Y₂:Type*} (W:X->Y₁×Y₂ -> G) : (X×X)->((Y₁×Y₁)×(Y₂×Y₂))->G:= fun x yz=>W x.1 (yz.1.1,yz.2.1)*W x.2 (yz.1.2,yz.2.2)
lemma qbz {X Y₁ Y₂:Type*} [FT X] [FT Y₁] [FT Y₂] {W:X->Y₁×Y₂ -> G} (hW:IsBC W):IsBC (qm W):=by
 refine ⟨fun x yz=>_mn (hW.1 _ _) (hW.1 _ _),fun x=>?_⟩
 dsimp [qm]
 let e:((Y₁×Y₁)×(Y₂×Y₂)) ≃ ((Y₁×Y₂)×(Y₁×Y₂)):=Equiv.prodProdProdComm _ _ _ _
 have a:(∑ yz:(Y₁×Y₁)×(Y₂×Y₂),W x.1 (yz.1.1,yz.2.1)*W x.2 (yz.1.2,yz.2.2)) = ∑ p:(Y₁×Y₂)×(Y₁×Y₂),W x.1 p.1*W x.2 p.2:=_fse e _ _ (fun _=>rfl);rw [a,_sp,← Finset.sum_mul_sum,hW.2,hW.2,_mo]
lemma ko {A B:Type*} [FT A] [FT B] (c:O->O->G) (f1:O->A->G) (f2:O->B->G) (e:∀ x,∑ a,f1 x a=1) (h:∀ x,∑ b,f2 x b=1) : (∑ a:A,∑ b:B,∑ x1:O,∑ x2:O,c x1 x2*f1 x1 a*f2 x2 b) = ∑ x1:O,∑ x2:O,c x1 x2:=by
 trans ∑ x1:O,∑ x2:O,c x1 x2*(∑ a:A,f1 x1 a)*(∑ b:B,f2 x2 b)
 · trans ∑ a:A,∑ x1:O,∑ b:B,∑ x2:O,c x1 x2*f1 x1 a*f2 x2 b
   · refine _sr (fun a _=>_cm)
   · rw [_cm];refine _sr (fun x1 _=>?_)
     trans ∑ a:A,∑ x2:O,∑ b:B,c x1 x2*f1 x1 a*f2 x2 b
     · refine _sr (fun a _=>_cm)
     · rw [_cm];refine _sr (fun x2 _=>?_)
       trans ∑ a:A,(c x1 x2*f1 x1 a) * ∑ b:B,f2 x2 b
       · refine _sr (fun a _=> by rw [_ms])
       · rw [← _sm,← _ms]
 · simp_rw [e,h,_mo]
noncomputable def v6 {kW kA N:ℕ} (K:O->O->G) (P_ax:Fin kW×Fin kA×(O×O)->G) : ((Fin kW×(Fin N×Fin N))×Fin kA)×(O×O)->G:=fun z=>
 ∑ x1:O,∑ x2:O,(P_ax (z.1.1.1,z.1.2,(x1,x2))/((N:G)*(N:G)))*K x1 z.2.1*K x2 z.2.2
noncomputable def v7 {kW kA N:ℕ} (K:O->O->G) (P_ax:Fin kW×Fin kA×(O×O)->G) : ((Fin kW×(Fin N×Fin N))×Fin kA)×(O×Fin (N+1))->G:=fun z=>
 ∑ x1:O,∑ x2:O,(P_ax (z.1.1.1,z.1.2,(x1,x2))/((N:G)*(N:G))) *K x1 z.2.1*(if g0 N (x2,z.1.1.2.2)=z.2.2 then 1 else 0)
noncomputable def v8 {kW kA N:ℕ} (K:O->O->G) (P_ax:Fin kW×Fin kA×(O×O)->G) : ((Fin kW×(Fin N×Fin N))×Fin kA)×(Fin (N+1)×O)->G:=fun z=>
 ∑ x1:O,∑ x2:O,(P_ax (z.1.1.1,z.1.2,(x1,x2))/((N:G)*(N:G))) *(if g0 N (x1,z.1.1.2.1)=z.2.1 then 1 else 0)*K x2 z.2.2
noncomputable def v9 {kW kA N:ℕ} (P_ax:Fin kW×Fin kA×(O×O)->G) : ((Fin kW×(Fin N×Fin N))×Fin kA)×(Fin (N+1)×Fin (N+1))->G:=fun z=>
 ∑ x1:O,∑ x2:O,(P_ax (z.1.1.1,z.1.2,(x1,x2))/((N:G)*(N:G))) *(if g0 N (x1,z.1.1.2.1)=z.2.1 then 1 else 0)*(if g0 N (x2,z.1.1.2.2)=z.2.2 then 1 else 0)
lemma qca {K:O->O->G} (hK:∀ x,qf (K x)) {kW kA:ℕ} {e:Fin kW×Fin kA×(O×O)->G} (hP:qf e) {b:O->G} (h4:push (fun t=>t.2.2.2) e=b) {N:ℕ} (hN:1<=N) : b 0*log (N:G)<=z9 (v7 (N:=N) K e):=by
 classical
 have h:(0:G)<(N:G):=Nat.cast_pos.mpr hN;have h3:(N:G)≠0:=_ng h;have y:(0:G)<(N:G)*(N:G):=mul_pos h h
 let q01:=v7 (N:=N) K e
 have k:∀ z,0<=q01 z:=fun z=>_sn (fun _ _=>_sn (fun _ _=>
  _mn (_mn (_dn (hP.1 _) (_lo y)) ((hK _).1 _)) (by split_ifs <;> norm_num)))
 let q:O×O->G:=push (fun t=>t.2.2) e
 have r:push Prod.snd q=b:=(by dsimp [q];rw [T];exact h4);have i:qf b:=by rw [← h4];exact qk hP
 have j:∀ x1 x2:O,q (x1,x2)=∑ w:Fin kW,∑ a:Fin kA,e (w,a,(x1,x2)):=by
  intro x1 x2;simp only [q,push,_sp]
  refine _sr (fun w _=>_sr (fun a _=>?_))
  rw [_ss x1]
  · rw [_ss x2]
    · simp
    · intro x2' _ hne;simp [hne]
    · exact _nu
  · intro x1' _ hne;refine _sz (fun _ _=> by simp [hne])
  · exact _nu
 let eL:((Fin kW×(Fin N×Fin N))×Fin kA) ≃ ((Fin kW×Fin N×Fin kA)×Fin N):=
  { toFun:=fun t=>((t.1.1,t.1.2.1,t.2),t.1.2.2)
    invFun:=fun t=>((t.1.1,(t.1.2.1,t.2)),t.1.2.2)
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl }
 let rA:=push (Equiv.prodCongr eL (Equiv.refl _)) q01
 have h6:z9 rA=z9 q01:=by
  dsimp [rA,z9]
  have h1:o (push Prod.fst (push (Equiv.prodCongr eL (Equiv.refl _)) q01))=o (push Prod.fst q01):=by
    rw [T];have:push (Prod.fst ∘ ⇑(Equiv.prodCongr eL (Equiv.refl (O×Fin (N+1))))) q01 = push eL (push Prod.fst q01):=(by rw [T];rfl);rw [this,qa]
  have h2:push Prod.snd (push (Equiv.prodCongr eL (Equiv.refl _)) q01)=push Prod.snd q01:=by
    rw [T];rfl
  rw [h1,h2,qa]
 have h7:=kz (p:=rA) (qe k);have h5:=qac (p:=push (fun t=>(t.1.2,t.2)) rA) (qe (qe k))
 have v:push (fun t:Fin N×(O×Fin (N+1))=>(t.1,t.2.2)) (push (fun t:((Fin kW×Fin N×Fin kA)×Fin N)×(O×Fin (N+1))=>(t.1.2,t.2)) rA) = push (fun xk:O×Fin N=>(xk.2,g0 N xk)) (fun xk=>b xk.1/(N:G)):=by
  funext ⟨k2,r2⟩;dsimp [rA];rw [T,T];simp only [push,_sp]
  have hL:(∑ w:Fin kW,∑ k1:Fin N,∑ k2':Fin N,∑ a:Fin kA,∑ y1:O,∑ r2':Fin (N+1),
      if (k2',r2')=(k2,r2) then q01 (((w,(k1,k2')),a),(y1,r2')) else 0) =
      ∑ x2:O,if g0 N (x2,k2)=r2 then b x2/(N:G) else 0:=by
    trans ∑ w:Fin kW,∑ k1:Fin N,∑ a:Fin kA,∑ y1:O,q01 (((w,(k1,k2)),a),(y1,r2))
    · refine _sr (fun w _=>_sr (fun k1 _=>?_))
      rw [_ss k2]
      · refine _sr (fun a _=>_sr (fun y1 _=>?_))
        rw [_ss r2]
        · simp
        · intro r2' _ hne;simp [hne]
        · exact _nu
      · intro k2' _ hne;refine _sz (fun _ _=>_sz (fun _ _=>
          _sz (fun _ _=> by simp [hne])))
      · exact _nu
    · trans ∑ w:Fin kW,∑ k1:Fin N,∑ a:Fin kA,∑ x1:O,∑ x2:O,(e (w,a,(x1,x2))/((N:G)*(N:G)))*(if g0 N (x2,k2)=r2 then 1 else 0)
      · refine _sr (fun w _=>_sr (fun k1 _=>
          _sr (fun a _=>?_)))
        dsimp [q01,v7];rw [_cm];refine _sr (fun x1 _=>?_)
        rw [_cm];refine _sr (fun x2 _=>?_)
        trans (e (w,a,(x1,x2))/((N:G)*(N:G)))*(∑ y1:O,K x1 y1) *(if g0 N (x2,k2)=r2 then 1 else 0)
        · rw [_ms,_sm]
        · rw [(hK x1).2,_mo]
      · trans ∑ k1:Fin N,∑ x2:O,(if g0 N (x2,k2)=r2 then (1:G) else 0) *(∑ x1:O,q (x1,x2))/((N:G)*(N:G))
        · rw [_cm];refine _sr (fun k1 _=>?_)
          trans ∑ x2:O,∑ x1:O,∑ w:Fin kW,∑ a:Fin kA,(e (w,a,(x1,x2))/((N:G)*(N:G)))*(if g0 N (x2,k2)=r2 then 1 else 0)
          · trans ∑ w:Fin kW,∑ x1:O,∑ x2:O,∑ a:Fin kA,(e (w,a,(x1,x2))/((N:G)*(N:G)))*(if g0 N (x2,k2)=r2 then 1 else 0)
            · refine _sr (fun w _=>?_)
              rw [_cm];refine _sr (fun x1 _=>_cm)
            · rw [_cm]
              trans ∑ x1:O,∑ x2:O,∑ w:Fin kW,∑ a:Fin kA,(e (w,a,(x1,x2))/((N:G)*(N:G)))*(if g0 N (x2,k2)=r2 then 1 else 0)
              · refine _sr (fun x1 _=>_cm)
              · exact _cm
          · refine _sr (fun x2 _=>?_)
            simp_rw [j,_ms,_sd]
            refine _sr (fun x1 _=>_sr (fun w _=>
              _sr (fun a _=> by ring)))
        · rw [_sct,_cu,_cf,nsmul_eq_mul,_ms]
          refine _sr (fun x2 _=>?_)
          have h0:∑ x1:O,q (x1,x2)=b x2:=(by rw [← r,wm]);rw [h0];split_ifs <;> [field_simp [h3];ring]
  have hR:(∑ x2:O,∑ k2':Fin N,if (k2',g0 N (x2,k2'))=(k2,r2) then b x2/(N:G) else 0) = ∑ x2:O,if g0 N (x2,k2)=r2 then b x2/(N:G) else 0:=by
    refine _sr (fun x2 _=>?_)
    rw [_ss k2]
    · simp
    · intro k2' _ hne;simp [hne]
    · exact _nu
  rw [hR];refine Eq.trans ?_ hL
  refine _sr (fun w _=>_sr (fun k1 _=>_sr (fun k2' _=>
    _sr (fun a _=>_sr (fun y1 _=>_sr (fun r2' _=> by
      simp only [Function.comp_apply,Equiv.prodCongr_apply,Equiv.refl_apply,Prod.map_apply];dsimp only [eL,Equiv.coe_fn_mk]))))))
 rw [v,qbx hN i] at h5;linarith
lemma qcb {K:O->O->G} (hK:∀ x,qf (K x)) {kW kA:ℕ} {e:Fin kW×Fin kA×(O×O)->G} (hP:qf e) {b:O->G} (h4:push (fun t=>t.2.2.1) e=b) {N:ℕ} (hN:1<=N) : b 0*log (N:G)<=z9 (v8 (N:=N) K e):=by
 classical
 have h:(0:G)<(N:G):=Nat.cast_pos.mpr hN;have h3:(N:G)≠0:=_ng h;have y:(0:G)<(N:G)*(N:G):=mul_pos h h
 let q10:=v8 (N:=N) K e
 have k:∀ z,0<=q10 z:=fun z=>_sn (fun _ _=>_sn (fun _ _=>
  _mn (_mn (_dn (hP.1 _) (_lo y)) (by split_ifs <;> norm_num)) ((hK _).1 _)))
 let q:O×O->G:=push (fun t=>t.2.2) e
 have r:push Prod.fst q=b:=(by dsimp [q];rw [T];exact h4);have i:qf b:=by rw [← h4];exact qk hP
 have j:∀ x1 x2:O,q (x1,x2)=∑ w:Fin kW,∑ a:Fin kA,e (w,a,(x1,x2)):=by
  intro x1 x2;simp only [q,push,_sp]
  refine _sr (fun w _=>_sr (fun a _=>?_))
  rw [_ss x1]
  · rw [_ss x2]
    · simp
    · intro x2' _ hne;simp [hne]
    · exact _nu
  · intro x1' _ hne;refine _sz (fun _ _=> by simp [hne])
  · exact _nu
 let eL:((Fin kW×(Fin N×Fin N))×Fin kA) ≃ ((Fin kW×Fin N×Fin kA)×Fin N):=
  { toFun:=fun t=>((t.1.1,t.1.2.2,t.2),t.1.2.1)
    invFun:=fun t=>((t.1.1,(t.2,t.1.2.1)),t.1.2.2)
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl }
 let rA:=push (Equiv.prodCongr eL (_epc (Fin (N+1)) (O))) q10
 have h6:z9 rA=z9 q10:=by
  dsimp [rA,z9]
  have h1:o (push Prod.fst (push (Equiv.prodCongr eL (_epc (Fin (N+1)) (O))) q10))=o (push Prod.fst q10):=by
    rw [T];have:push (Prod.fst ∘ ⇑(Equiv.prodCongr eL (_epc (Fin (N+1)) (O)))) q10 = push eL (push Prod.fst q10):=(by rw [T];rfl);rw [this,qa]
  have h2:o (push Prod.snd (push (Equiv.prodCongr eL (_epc (Fin (N+1)) (O))) q10))=o (push Prod.snd q10):=by
    rw [T];have:push (Prod.snd ∘ ⇑(Equiv.prodCongr eL (_epc (Fin (N+1)) (O)))) q10 = push (_epc (Fin (N+1)) (O)) (push Prod.snd q10):=(by rw [T];rfl);rw [this,qa]
  rw [h1,h2,qa]
 have h7:=kz (p:=rA) (qe k);have h5:=qac (p:=push (fun t=>(t.1.2,t.2)) rA) (qe (qe k))
 have v:push (fun t:Fin N×(O×Fin (N+1))=>(t.1,t.2.2)) (push (fun t:((Fin kW×Fin N×Fin kA)×Fin N)×(O×Fin (N+1))=>(t.1.2,t.2)) rA) = push (fun xk:O×Fin N=>(xk.2,g0 N xk)) (fun xk=>b xk.1/(N:G)):=by
  funext ⟨k1,r1⟩;dsimp [rA];rw [T,T];simp only [push,_sp]
  have hL:(∑ w:Fin kW,∑ k1':Fin N,∑ k2:Fin N,∑ a:Fin kA,∑ r1':Fin (N+1),∑ y2:O,
      if (k1',r1')=(k1,r1) then q10 (((w,(k1',k2)),a),(r1',y2)) else 0) =
      ∑ x1:O,if g0 N (x1,k1)=r1 then b x1/(N:G) else 0:=by
    trans ∑ w:Fin kW,∑ k2:Fin N,∑ a:Fin kA,∑ y2:O,q10 (((w,(k1,k2)),a),(r1,y2))
    · refine _sr (fun w _=>?_)
      rw [_ss k1]
      · refine _sr (fun k2 _=>_sr (fun a _=>?_))
        rw [_ss r1]
        · refine _sr (fun _ _=> by simp)
        · intro r1' _ hne;refine _sz (fun _ _=> by simp [hne])
        · exact _nu
      · intro k1' _ hne;refine _sz (fun _ _=>_sz (fun _ _=>
          _sz (fun _ _=>_sz (fun _ _=> by simp [hne]))))
      · exact _nu
    · trans ∑ w:Fin kW,∑ k2:Fin N,∑ a:Fin kA,∑ x1:O,∑ x2:O,(e (w,a,(x1,x2))/((N:G)*(N:G)))*(if g0 N (x1,k1)=r1 then 1 else 0)
      · refine _sr (fun w _=>_sr (fun k2 _=>
          _sr (fun a _=>?_)))
        dsimp [q10,v8];rw [_cm];refine _sr (fun x1 _=>?_)
        rw [_cm];refine _sr (fun x2 _=>?_)
        trans (e (w,a,(x1,x2))/((N:G)*(N:G)))*(if g0 N (x1,k1)=r1 then 1 else 0) *(∑ y2:O,K x2 y2)
        · rw [_ms]
        · rw [(hK x2).2,_mo]
      · trans ∑ k2:Fin N,∑ x1:O,(if g0 N (x1,k1)=r1 then (1:G) else 0) *(∑ x2:O,q (x1,x2))/((N:G)*(N:G))
        · rw [_cm];refine _sr (fun k2 _=>?_)
          trans ∑ x1:O,∑ x2:O,∑ w:Fin kW,∑ a:Fin kA,(e (w,a,(x1,x2))/((N:G)*(N:G)))*(if g0 N (x1,k1)=r1 then 1 else 0)
          · trans ∑ w:Fin kW,∑ x1:O,∑ x2:O,∑ a:Fin kA,(e (w,a,(x1,x2))/((N:G)*(N:G)))*(if g0 N (x1,k1)=r1 then 1 else 0)
            · refine _sr (fun w _=>?_)
              rw [_cm];refine _sr (fun x1 _=>_cm)
            · rw [_cm];refine _sr (fun x1 _=>_cm)
          · refine _sr (fun x1 _=>?_)
            simp_rw [j,_ms,_sd]
            refine _sr (fun x2 _=>_sr (fun w _=>
              _sr (fun a _=> by ring)))
        · rw [_sct,_cu,_cf,nsmul_eq_mul,_ms]
          refine _sr (fun x1 _=>?_)
          have h0:∑ x2:O,q (x1,x2)=b x1:=(by rw [← r,zh]);rw [h0];split_ifs <;> [field_simp [h3];ring]
  have hR:(∑ x1:O,∑ k1':Fin N,if (k1',g0 N (x1,k1'))=(k1,r1) then b x1/(N:G) else 0) = ∑ x1:O,if g0 N (x1,k1)=r1 then b x1/(N:G) else 0:=by
    refine _sr (fun x1 _=>?_)
    rw [_ss k1]
    · simp
    · intro k1' _ hne;simp [hne]
    · exact _nu
  rw [hR];refine Eq.trans ?_ hL
  refine _sr (fun w _=>_sr (fun k1' _=>_sr (fun k2 _=>
    _sr (fun a _=>_sr (fun r1' _=>_sr (fun y2 _=> by
      simp only [Function.comp_apply,Equiv.prodCongr_apply,Equiv.prodComm_apply,Prod.map_apply,Prod.swap];dsimp only [eL,Equiv.coe_fn_mk]))))))
 rw [v,qbx hN i] at h5;linarith
lemma qcc {kW kA:ℕ} {e:Fin kW×Fin kA×(O×O)->G} (hP:qf e) {b:O->G} (h4:push (fun t=>t.2.2.1) e=b) (h5:push (fun t=>t.2.2.2) e=b) {N:ℕ} (hN:1<=N) : (b 0+b 0)*log (N:G)-log 4<=z9 (v9 (N:=N) e):=by
 classical
 have j:(0:G)<(N:G):=Nat.cast_pos.mpr hN;have x:(0:G)<(N:G)*(N:G):=mul_pos j j
 let q11:=v9 (N:=N) e
 have y:∀ z,0<=q11 z:=fun z=>_sn (fun _ _=>_sn (fun _ _=>
  _mn (_mn (_dn (hP.1 _) (_lo x)) (by split_ifs <;> norm_num)) (by split_ifs <;> norm_num)))
 let h:O×O->G:=push (fun t=>t.2.2) e
 have k:qf h:=qk hP;have q:push Prod.fst h=b:=(by dsimp [h];rw [T];exact h4);have r:push Prod.snd h=b:=by dsimp [h];rw [T];exact h5
 have i:∀ x1 x2:O,h (x1,x2)=∑ w:Fin kW,∑ a:Fin kA,e (w,a,(x1,x2)):=by
  intro x1 x2;simp only [h,push,_sp]
  refine _sr (fun w _=>_sr (fun a _=>?_))
  rw [_ss x1]
  · rw [_ss x2]
    · simp
    · intro x2' _ hne;simp [hne]
    · exact _nu
  · intro x1' _ hne;refine _sz (fun _ _=> by simp [hne])
  · exact _nu
 let eL:((Fin kW×(Fin N×Fin N))×Fin kA) ≃ ((Fin kW×Fin kA)×(Fin N×Fin N)):=
  { toFun:=fun t=>((t.1.1,t.2),t.1.2)
    invFun:=fun t=>((t.1.1,t.2),t.1.2)
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl }
 let rA:=push (Equiv.prodCongr eL (Equiv.refl _)) q11
 have h3:z9 rA=z9 q11:=by
  dsimp [rA,z9]
  have h1:o (push Prod.fst (push (Equiv.prodCongr eL (Equiv.refl _)) q11))=o (push Prod.fst q11):=by
    rw [T];have:push (Prod.fst ∘ ⇑(Equiv.prodCongr eL (Equiv.refl (Fin (N+1)×Fin (N+1))))) q11 = push eL (push Prod.fst q11):=(by rw [T];rfl);rw [this,qa]
  have h2:push Prod.snd (push (Equiv.prodCongr eL (Equiv.refl _)) q11)=push Prod.snd q11:=by
    rw [T];rfl
  rw [h1,h2,qa]
 have h0:=kz (p:=rA) (qe y)
 have v:push (fun t:((Fin kW×Fin kA)×(Fin N×Fin N))×(Fin (N+1)×Fin (N+1))=>(t.1.2,t.2)) rA = push (fun t:(O×O)×(Fin N×Fin N)=>
      (t.2,(g0 N (t.1.1,t.2.1),g0 N (t.1.2,t.2.2))))
      (fun t=>h t.1/((N:G)*(N:G))):=by
  funext ⟨⟨k1,k2⟩,⟨r1,r2⟩⟩;dsimp [rA];rw [T];simp only [push,_sp]
  have hL:(∑ w:Fin kW,∑ k1':Fin N,∑ k2':Fin N,∑ a:Fin kA,∑ r1':Fin (N+1),∑ r2':Fin (N+1),
      if ((k1',k2'),(r1',r2'))=((k1,k2),(r1,r2)) then q11 (((w,(k1',k2')),a),(r1',r2')) else 0) =
      ∑ x1:O,∑ x2:O,
        if g0 N (x1,k1)=r1/\g0 N (x2,k2)=r2 then h (x1,x2)/((N:G)*(N:G)) else 0:=by
    trans ∑ w:Fin kW,∑ a:Fin kA,q11 (((w,(k1,k2)),a),(r1,r2))
    · refine _sr (fun w _=>?_)
      rw [_ss k1]
      · rw [_ss k2]
        · refine _sr (fun a _=>?_)
          rw [_ss r1]
          · rw [_ss r2]
            · simp
            · intro r2' _ hne;simp [hne]
            · exact _nu
          · intro r1' _ hne;refine _sz (fun _ _=> by simp [hne])
          · exact _nu
        · intro k2' _ hne;refine _sz (fun _ _=>_sz (fun _ _=>
            _sz (fun _ _=> by simp [hne])))
        · exact _nu
      · intro k1' _ hne;refine _sz (fun _ _=>_sz (fun _ _=>
          _sz (fun _ _=>_sz (fun _ _=> by simp [hne]))))
      · exact _nu
    · dsimp [q11,v9]
      trans ∑ x1:O,∑ x2:O,∑ w:Fin kW,∑ a:Fin kA,(e (w,a,(x1,x2))/((N:G)*(N:G))) *(if g0 N (x1,k1)=r1 then 1 else 0)*(if g0 N (x2,k2)=r2 then 1 else 0)
      · trans ∑ w:Fin kW,∑ x1:O,∑ x2:O,∑ a:Fin kA,(e (w,a,(x1,x2))/((N:G)*(N:G))) *(if g0 N (x1,k1)=r1 then 1 else 0)*(if g0 N (x2,k2)=r2 then 1 else 0)
        · refine _sr (fun w _=>?_)
          rw [_cm];refine _sr (fun x1 _=>_cm)
        · rw [_cm];refine _sr (fun x1 _=>_cm)
      · refine _sr (fun x1 _=>_sr (fun x2 _=>?_))
        rw [i x1 x2]
        by_cases h1:g0 N (x1,k1)=r1 <;> by_cases h2:g0 N (x2,k2)=r2 <;>
          simp [h1,h2,_sd]
  have hR:(∑ x1:O,∑ x2:O,∑ k1':Fin N,∑ k2':Fin N,
      if ((k1',k2'),(g0 N (x1,k1'),g0 N (x2,k2')))=((k1,k2),(r1,r2)) then h (x1,x2)/((N:G)*(N:G)) else 0) =
      ∑ x1:O,∑ x2:O,
        if g0 N (x1,k1)=r1/\g0 N (x2,k2)=r2 then h (x1,x2)/((N:G)*(N:G)) else 0:=by
    refine _sr (fun x1 _=>_sr (fun x2 _=>?_))
    rw [_ss k1]
    · rw [_ss k2]
      · simp
      · intro k2' _ hne;simp [hne]
      · exact _nu
    · intro k1' _ hne;refine _sz (fun _ _=> by simp [hne])
    · exact _nu
  rw [hR];refine Eq.trans ?_ hL
  refine _sr (fun w _=>_sr (fun k1 _=>_sr (fun k2' _=>
    _sr (fun a _=>_sr (fun y1 _=>_sr (fun r2' _=> by
      simp only [Function.comp_apply,Equiv.prodCongr_apply,Equiv.refl_apply,Prod.map_apply];dsimp only [eL,Equiv.coe_fn_mk]))))))
 have h6:=qco hN k;rw [q,r] at h6;rw [v] at h0;linarith
lemma w6 {K:O->O->G} (hK:∀ x,qf (K x)) {kW kA:ℕ} {h:Fin kW×Fin kA×(O×O)->G} (hP:qf h) {j:O->G} (v2:push (fun t=>t.2.2.1) h=j) (v3:push (fun t=>t.2.2.2) h=j) {N:ℕ} (hN:1<=N) {b:G} (h6:0<=b) (g8:b<=1) :
   let jK:(Fin kW×Fin kA)×(O×O)->G:=
     fun z=> ∑ x1:O,∑ x2:O,h (z.1.1,z.1.2,(x1,x2))*K x1 z.2.1*K x2 z.2.2
   let Ks:(O×Fin N)->(O ⊕ Fin (N+1))->G:=fun xk s=>
     match s with
     | Sum.inl y=>b*K xk.1 y
     | Sum.inr r=>(1-b)*if g0 N xk=r then 1 else 0
   let jKs:((Fin kW×(Fin N×Fin N))×Fin kA)×((O ⊕ Fin (N+1))×(O ⊕ Fin (N+1)))->G:=
     fun z=> ∑ x1:O,∑ x2:O,(h (z.1.1.1,z.1.2,(x1,x2))/((N:G)*(N:G))) *Ks (x1,z.1.1.2.1) z.2.1*Ks (x2,z.1.1.2.2) z.2.2
   b*b*z9 jK+2*(1-b)*j 0*log (N:G)-(1-b)*(1-b)*log 4<=z9 jKs/\
   b*b*zl (ql jK)<=zl (ql jKs):=by
 intro jK Ks jKs
 have:Nonempty (Fin N):=⟨⟨0,hN⟩⟩
 have h9:(0:G)<(N:G):=Nat.cast_pos.mpr hN
 have g9:(N:G)≠0:=_ng h9
 have h0:(0:G)<(N:G)*(N:G):=mul_pos h9 h9
 have g4:(Fintype.card (Fin N×Fin N):G)=(N:G)*(N:G):=by
   rw [Fintype.card_prod,_cf];push_cast;rfl
 have v:∀ (x:O) (k:Fin N),(∑ r:Fin (N+1),if g0 N (x,k)=r then (1:G) else 0)=1:= fun x k=> by simp [Finset.sum_ite_eq]
 let q00:=v6 (N:=N) K h
 let q01:=v7 (N:=N) K h
 let q10:=v8 (N:=N) K h
 let q11:=v9 (N:=N) h
 let m0:(Fin kW×(Fin N×Fin N))×Fin kA->G:=fun z=>
   (∑ x1:O,∑ x2:O,h (z.1.1,z.2,(x1,x2)))/((N:G)*(N:G))
 have h5:∑ z,m0 z=1:=by
   dsimp [m0];simp_rw [_sp]
   trans ∑ w:Fin kW,∑ a:Fin kA,∑ x1:O,∑ x2:O,h (w,a,(x1,x2))
   · refine _sr (fun w _=>?_)
     trans ∑ k1:Fin N,∑ k2:Fin N,(∑ a:Fin kA,∑ x1:O,∑ x2:O,h (w,a,(x1,x2)))/((N:G)*(N:G))
     · refine _sr (fun k1 _=>_sr (fun k2 _=>(_sd _ _ _).symm))
     · simp_rw [_sct,_cu,_cf,nsmul_eq_mul];field_simp [g9]
   · have k0:=hP.2;simp_rw [_sp] at k0;exact k0
 have q:push Prod.fst q00=m0:=by
   funext z;rw [zh,_sp];dsimp [q00,v6,m0]
   rw [ko (fun x1 x2=>h (z.1.1,z.2,(x1,x2))/((N:G)*(N:G))) K K (fun x=>(hK x).2) (fun x=>(hK x).2)]
   simp_rw [← _sd]
 have g1:push Prod.fst q01=m0:=by
   funext z;rw [zh,_sp];dsimp [q01,v7,m0]
   rw [ko (fun x1 x2=>h (z.1.1,z.2,(x1,x2))/((N:G)*(N:G))) K (fun x2 r2=> if g0 N (x2,z.1.2.2)=r2 then 1 else 0) (fun x=>(hK x).2) (fun x=>v x _)]
   simp_rw [← _sd]
 have g2:push Prod.fst q10=m0:=by
   funext z;rw [zh,_sp];dsimp [q10,v8,m0]
   rw [ko (fun x1 x2=>h (z.1.1,z.2,(x1,x2))/((N:G)*(N:G))) (fun x1 r1=> if g0 N (x1,z.1.2.1)=r1 then 1 else 0) K (fun x=>v x _) (fun x=>(hK x).2)]
   simp_rw [← _sd]
 have g3:push Prod.fst q11=m0:=by
   funext z;rw [zh,_sp];dsimp [q11,v9,m0]
   rw [ko (fun x1 x2=>h (z.1.1,z.2,(x1,x2))/((N:G)*(N:G))) (fun x1 r1=> if g0 N (x1,z.1.2.1)=r1 then 1 else 0) (fun x2 r2=> if g0 N (x2,z.1.2.2)=r2 then 1 else 0) (fun x=>v x _) (fun x=>v x _)]
   simp_rw [← _sd]
 have k3:qf q00:=⟨fun z=>_sn (fun _ _=>_sn (fun _ _=>
   _mn (_mn (_dn (hP.1 _) (_lo h0)) ((hK _).1 _)) ((hK _).1 _))),
   by rw [← (wd Prod.fst q00),q,h5]⟩
 have u0:qf q01:=⟨fun z=>_sn (fun _ _=>_sn (fun _ _=>
   _mn (_mn (_dn (hP.1 _) (_lo h0)) ((hK _).1 _)) (by split_ifs <;> norm_num))),
   by rw [← (wd Prod.fst q01),g1,h5]⟩
 have u1:qf q10:=⟨fun z=>_sn (fun _ _=>_sn (fun _ _=>
   _mn (_mn (_dn (hP.1 _) (_lo h0)) (by split_ifs <;> norm_num)) ((hK _).1 _))),
   by rw [← (wd Prod.fst q10),g2,h5]⟩
 have u2:qf q11:=⟨fun z=>_sn (fun _ _=>_sn (fun _ _=>
   _mn (_mn (_dn (hP.1 _) (_lo h0)) (by split_ifs <;> norm_num)) (by split_ifs <;> norm_num))),
   by rw [← (wd Prod.fst q11),g3,h5]⟩
 have g7:z9 jKs=b*b*z9 q00+b*(1-b)*z9 q01 +(1-b)*b*z9 q10+(1-b)*(1-b)*z9 q11:=by
   have h4:=jv h6 g8 k3 u0 u1 u2 (by rw [g1,q]) (by rw [g2,q]) (by rw [g3,q])
   dsimp only at h4;rw [← h4];congr 1
   funext ⟨a,s1,s2⟩
   rcases s1 with y1 | r1 <;> rcases s2 with y2 | r2 <;> (dsimp [jKs,Ks,q00,q01,q10,q11,v6,v7,v8,v9];rw [_ms];refine _sr (fun x1 _=>?_);rw [_ms];refine _sr (fun x2 _=> by ring))
 have g5:zl (ql jKs)=b*b*zl (ql q00)+b*(1-b)*zl (ql q01) +(1-b)*b*zl (ql q10)+(1-b)*(1-b)*zl (ql q11):=by
   have h4:=qa0 h6 g8 k3 u0 u1 u2 (by rw [g1,q]) (by rw [g2,q]) (by rw [g3,q])
   dsimp only at h4;rw [← h4];congr 1;congr 1
   funext ⟨a,s1,s2⟩
   rcases s1 with y1 | r1 <;> rcases s2 with y2 | r2 <;> (dsimp [jKs,Ks,q00,q01,q10,q11,v6,v7,v8,v9];rw [_ms];refine _sr (fun x1 _=>?_);rw [_ms];refine _sr (fun x2 _=> by ring))
 have h7:qf jK:=by
   refine ⟨fun z=>_sn (fun _ _=>_sn (fun _ _=>
     _mn (_mn (hP.1 _) ((hK _).1 _)) ((hK _).1 _))),?_⟩
   have h8:=k3.2
   have e0:∀ z,q00 z=jK ((z.1.1.1,z.1.2),z.2)/((N:G)*(N:G)):=fun z=> by
     dsimp [q00,v6,jK];rw [_sd];refine _sr (fun x1 _=>?_)
     rw [_sd];refine _sr (fun x2 _=> by ring)
   simp_rw [e0,_sp] at h8
   have e1:∑ z,jK z=∑ w:Fin kW,∑ a:Fin kA,∑ y1:O,∑ y2:O,jK ((w,a),(y1,y2)):=by
     simp_rw [_sp]
   rw [e1]
   have e5:∑ w:Fin kW,∑ k1:Fin N,∑ k2:Fin N,∑ a:Fin kA,∑ y1:O,∑ y2:O,jK ((w,a),(y1,y2))/((N:G)*(N:G)) = ∑ w:Fin kW,∑ a:Fin kA,∑ y1:O,∑ y2:O,jK ((w,a),(y1,y2)):=by
     refine _sr (fun w _=>?_)
     trans ∑ k1:Fin N,∑ k2:Fin N,(∑ a:Fin kA,∑ y1:O,∑ y2:O,jK ((w,a),(y1,y2)))/((N:G)*(N:G))
     · refine _sr (fun k1 _=>_sr (fun k2 _=> by simp_rw [← _sd]))
     · simp_rw [_sct,_cu,_cf,nsmul_eq_mul];field_simp [g9]
   rw [← e5];exact h8
 have u6:z9 q00=z9 jK:=by
   let eL:((Fin kW×(Fin N×Fin N))×Fin kA) ≃ ((Fin kW×Fin kA)×(Fin N×Fin N)):=
     { toFun:=fun t=>((t.1.1,t.2),t.1.2)
       invFun:=fun t=>((t.1.1,t.2),t.1.2)
       left_inv:=fun _=>rfl
       right_inv:=fun _=>rfl }
   let u5:((Fin kW×Fin kA)×(Fin N×Fin N))×(O×O)->G:=
     fun t=>jK (t.1.1,t.2)/(Fintype.card (Fin N×Fin N):G)
   have u7:push (Equiv.prodCongr eL (Equiv.refl _)) q00=u5:=by
     funext ⟨⟨⟨w,a⟩,k1,k2⟩,y1,y2⟩;rw [zb];simp only [Equiv.prodCongr_symm,Equiv.refl_symm,Equiv.prodCongr_apply,Equiv.refl_apply,Prod.map_apply];dsimp [q00,v6,u5,jK,eL];rw [g4,_sd];refine _sr (fun x1 _=>?_)
     rw [_sd];refine _sr (fun x2 _=> by ring)
   have u3:z9 (push (Equiv.prodCongr eL (Equiv.refl _)) q00)=z9 q00:=by
     dsimp [z9]
     have h1:o (push Prod.fst (push (Equiv.prodCongr eL (Equiv.refl _)) q00))=o (push Prod.fst q00):=by
       rw [T];have:push (Prod.fst ∘ ⇑(Equiv.prodCongr eL (Equiv.refl (O×O)))) q00 = push eL (push Prod.fst q00):=(by rw [T];congr 1);rw [this,qa]
     have h2:push Prod.snd (push (Equiv.prodCongr eL (Equiv.refl _)) q00)=push Prod.snd q00:=by
       rw [T];congr 1
     rw [h1,h2,qa]
   rw [← u3,u7];exact qa1 h7
 have u4:zl (ql q00)=zl (ql jK):=by
   have g6:qf (ql jK):=by
     let e:((Fin kW×Fin kA)×(O×O)) ≃ (Fin kA×(O×O)×Fin kW):=
       { toFun:=fun t=>(t.1.2,t.2,t.1.1)
         invFun:=fun t=>((t.2.2,t.1),t.2.1)
         left_inv:=fun _=>rfl
         right_inv:=fun _=>rfl }
     exact ⟨fun t=>h7.1 _,(_fse e.symm _ _ (fun _=>rfl)).trans h7.2⟩
   have u8:ql q00=fun t:Fin kA×(O×O)×(Fin kW×(Fin N×Fin N))=>
       ql jK (t.1,t.2.1,t.2.2.1)/(Fintype.card (Fin N×Fin N):G):=by
     funext ⟨a,⟨y1,y2⟩,⟨w,k1,k2⟩⟩;dsimp [ql,q00,v6,jK];rw [g4,_sd]
     refine _sr (fun x1 _=>?_)
     rw [_sd];refine _sr (fun x2 _=> by ring)
   rw [u8];exact xg g6
 have u9:j 0*log (N:G)<=z9 q01:=qca hK hP v3 hN
 have v0:j 0*log (N:G)<=z9 q10:=qcb hK hP v2 hN
 have v1:(j 0+j 0)*log (N:G)-log 4<=z9 q11:=qcc hP v2 v3 hN
 have e2:0<=zl (ql q01):=ww (fun _=>u0.1 _)
 have e3:0<=zl (ql q10):=ww (fun _=>u1.1 _)
 have e4:0<=zl (ql q11):=ww (fun _=>u2.1 _)
 have i:0<=1-b:=by linarith
 constructor
 · rw [g7,u6];have h1:=_ml u9 (_mn h6 i);have h2:=_ml v0 (_mn i h6);have h3:=_ml v1 (_mn i i);linarith
 · rw [g5,u4];have h1:0<=b*(1-b)*zl (ql q01):=_mn (_mn h6 i) e2;have h2:0<=(1-b)*b*zl (ql q10):=_mn (_mn i h6) e3;have h3:0<=(1-b)*(1-b)*zl (ql q11):=_mn (_mn i i) e4;linarith
theorem j9 {W:O->O×O->G} (hW:IsBC W) {j:O->G} {kW kU kV:ℕ} {P2:Fin kW×Fin kU×Fin kV×(O×O)->G} (u4:qf P2) (e9:push (fun t=>t.2.2.2.1) P2=j) (a0:push (fun t=>t.2.2.2.2) P2=j) {N:ℕ} (hN:1<=N) {e:G} (h0:0<=e) (g3:e<=1) :
   let j2:(Fin kW×Fin kU×Fin kV×(O×O))×((O×O)×(O×O))->G:=
     fun z=>P2 z.1*qm W z.1.2.2.2 z.2
   let IUV_W:=zl (push (fun t=>(t.2.1,t.2.2.1,t.1)) P2)
   let L0:=z9 (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) j2) +
             zl (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) j2)-IUV_W
   let L1:=zl (push (fun z=>(z.1.2.1,z.2.1,z.1.1)) j2) +
             z9 (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) j2)-IUV_W
   let S_nat:G:=e*e*min L0 L1+2*(1-e)*j 0*log (N:G) -
     (1-e*e)*IUV_W-(1-e)*(1-e)*log 4
   0<=S_nat->
   ∃ R₁ R₂:G,R₁ + R₂=S_nat/log 2/\ (R₁,R₂) ∈ martonInnerBound (qm (qz W N e)):=by
 classical
 intro j2 IUV_W L0 L1 S_nat hS0
 have:Nonempty (Fin N):=⟨⟨0,hN⟩⟩
 have h6:(0:G)<(N:G):=Nat.cast_pos.mpr hN
 have e7:(N:G)≠0:=_ng h6
 have h9:(0:G)<(N:G)*(N:G):=mul_pos h6 h6
 have a4:(N:G)*(N:G)≠0:=_ng h9
 have g4:0<log 2:=_lp (by norm_num)
 have u5:(Fintype.card (Fin N×Fin N):G)=(N:G)*(N:G):=by
   rw [Fintype.card_prod,_cf];push_cast;rfl
 let Ws:=qz W N e
 let v2:=qm Ws
 have a5:IsBC Ws:=vo hW N h0 g3
 have a1:IsBC v2:=qbz a5
 let KY:O->O->G:=fun x y=> ∑ z:O,W x (y,z)
 let KZ:O->O->G:=fun x z=> ∑ y:O,W x (y,z)
 have u6:∀ x,qf (KY x):=fun x=>
   ⟨fun y=>_sn (fun z _=>hW.1 x (y,z)),by dsimp [KY];rw [← _sp];exact hW.2 x⟩
 have u7:∀ x,qf (KZ x):=fun x=>
   ⟨fun z=>_sn (fun y _=>hW.1 x (y,z)),by dsimp [KZ];rw [_cm,← _sp];exact hW.2 x⟩
 let eQ:(Fin kW×(Fin N×Fin N)) ≃ Fin (kW*(N*N)):=
   ((Equiv.refl (Fin kW)).prodCongr finProdFinEquiv).trans finProdFinEquiv
 let k:Fin (kW*(N*N))×Fin kU×Fin kV×((O×Fin N)×(O×Fin N))->G:=
   fun t=>
     let wk:=eQ.symm t.1
     if t.2.2.2.1.2=wk.2.1/\t.2.2.2.2.2=wk.2.2
     then P2 (wk.1,t.2.1,t.2.2.1,(t.2.2.2.1.1,t.2.2.2.2.1))/((N:G)*(N:G))
     else 0
 have a2:qf k:=by
   refine ⟨fun t=> by dsimp [k];split_ifs;exact _dn (u4.1 _) (_lo h9);rfl,?_⟩
   let eT:(Fin (kW*(N*N))×Fin kU×Fin kV×((O×Fin N)×(O×Fin N))) ≃
       ((Fin kW×(Fin N×Fin N))×Fin kU×Fin kV×((O×Fin N)×(O×Fin N))):=
     Equiv.prodCongr eQ.symm (Equiv.refl _)
   have a3:∑ t,k t=∑ s:(Fin kW×(Fin N×Fin N))×Fin kU×Fin kV×((O×Fin N)×(O×Fin N)),
       if s.2.2.2.1.2=s.1.2.1/\s.2.2.2.2.2=s.1.2.2
       then P2 (s.1.1,s.2.1,s.2.2.1,(s.2.2.2.1.1,s.2.2.2.2.1))/((N:G)*(N:G)) else 0:=
     _fse eT _ _ (fun _=>rfl)
   rw [a3];simp_rw [_sp]
   trans ∑ w:Fin kW,∑ k1:Fin N,∑ k2:Fin N,∑ u:Fin kU,∑ v:Fin kV,∑ x1:O,∑ x2:O,P2 (w,u,v,(x1,x2))/((N:G)*(N:G))
   · refine _sr (fun w _=>_sr (fun k1 _=>_sr (fun k2 _=>
       _sr (fun u _=>_sr (fun v _=>_sr (fun x1 _=>?_))))))
     rw [_ss k1]
     · refine _sr (fun x2 _=>?_)
       rw [_ss k2]
       · simp
       · intro k2' _ hne;simp [hne]
       · exact _nu
     · intro k1' _ hne;refine _sz (fun x2 _=>_sz (fun k2' _=> by simp [hne]))
     · exact _nu
   · trans ∑ w:Fin kW,∑ u:Fin kU,∑ v:Fin kV,∑ x1:O,∑ x2:O,P2 (w,u,v,(x1,x2))
     · refine _sr (fun w _=>?_)
       trans ∑ k1:Fin N,∑ k2:Fin N,(∑ u:Fin kU,∑ v:Fin kV,∑ x1:O,∑ x2:O,P2 (w,u,v,(x1,x2)))/((N:G)*(N:G))
       · refine _sr (fun k1 _=>_sr (fun k2 _=> by simp_rw [← _sd]))
       · simp_rw [_sct,_cu,_cf,nsmul_eq_mul];field_simp [e7]
     · have g7:=u4.2;simp_rw [_sp] at g7;exact g7
 let PU:Fin kW×Fin kU×(O×O)->G:=push (fun t=>(t.1,t.2.1,t.2.2.2)) P2
 let PV:Fin kW×Fin kV×(O×O)->G:=push (fun t=>(t.1,t.2.2.1,t.2.2.2)) P2
 have v3:push (fun t=>t.2.2.1) PU=j:=by dsimp [PU];rw [T];exact e9
 have e0:push (fun t=>t.2.2.2) PU=j:=by dsimp [PU];rw [T];exact a0
 have e1:push (fun t=>t.2.2.1) PV=j:=by dsimp [PV];rw [T];exact e9
 have e2:push (fun t=>t.2.2.2) PV=j:=by dsimp [PV];rw [T];exact a0
 have h7:=w6 u6 (qk u4) v3 e0 hN h0 g3
 have h8:=w6 u7 (qk u4) e1 e2 hN h0 g3
 dsimp only at h7 h8
 have u8:∀ (xk:O×Fin N) (s:O ⊕ Fin (N+1)),(∑ z:O ⊕ Fin (N+1),Ws xk (s,z)) =
     match s with
     | Sum.inl y=>e*KY xk.1 y
     | Sum.inr r=>(1-e)*if g0 N xk=r then 1 else 0:=by
   intro xk s;rw [Fintype.sum_sum_type];rcases s with y | r
   · have hz:∑ z:Fin (N+1),Ws xk (Sum.inl y,Sum.inr z)=0:= _sz (fun _ _=>rfl);rw [hz,_az];dsimp [Ws,qz,KY];rw [_ms]
   · have hy:∑ y:O,Ws xk (Sum.inr r,Sum.inl y)=0:= _sz (fun _ _=>rfl);rw [hy,zero_add];dsimp [Ws,qz,qp];rw [← _ms];congr 1
     by_cases h:g0 N xk=r
     · rw [if_pos h,_ss r]
       · simp [h]
       · intro z _ hne;have:(r,z)≠(g0 N xk,g0 N xk):=fun heq=>hne ((Prod.mk.inj heq).2.trans h);simp [this]
       · exact _nu
     · rw [if_neg h];refine _sz (fun z _=>?_)
       have:(r,z)≠(g0 N xk,g0 N xk):=fun heq=>h (Prod.mk.inj heq).1.symm;simp [this]
 have u9:∀ (xk:O×Fin N) (s:O ⊕ Fin (N+1)),(∑ y:O ⊕ Fin (N+1),Ws xk (y,s)) =
     match s with
     | Sum.inl z=>e*KZ xk.1 z
     | Sum.inr r=>(1-e)*if g0 N xk=r then 1 else 0:=by
   intro xk s;rw [Fintype.sum_sum_type];rcases s with z | r
   · have hy:∑ r:Fin (N+1),Ws xk (Sum.inr r,Sum.inl z)=0:= _sz (fun _ _=>rfl);rw [hy,_az];dsimp [Ws,qz,KZ];rw [_ms]
   · have hy:∑ y:O,Ws xk (Sum.inl y,Sum.inr r)=0:= _sz (fun _ _=>rfl);rw [hy,zero_add];dsimp [Ws,qz,qp];rw [← _ms];congr 1
     by_cases h:g0 N xk=r
     · rw [if_pos h,_ss r]
       · simp [h]
       · intro y _ hne;have:(y,r)≠(g0 N xk,g0 N xk):=fun heq=>hne ((Prod.mk.inj heq).1.trans h);simp [this]
       · exact _nu
     · rw [if_neg h];refine _sz (fun y _=>?_)
       have:(y,r)≠(g0 N xk,g0 N xk):=fun heq=>h (Prod.mk.inj heq).2.symm;simp [this]
 let i:(Fin (kW*(N*N))×Fin kU×Fin kV×((O×Fin N)×(O×Fin N)))×
     (((O ⊕ Fin (N+1))×(O ⊕ Fin (N+1)))×((O ⊕ Fin (N+1))×(O ⊕ Fin (N+1))))->G:=
   fun z=>k z.1*v2 z.1.2.2.2 z.2
 have g8:∀ w u x1 x2,PU (w,u,(x1,x2))=∑ v:Fin kV,P2 (w,u,v,(x1,x2)):=by
   intro w u x1 x2;simp only [PU,push,_sp]
   rw [_ss w]
   · rw [_ss u]
     · refine _sr (fun v _=>?_)
       rw [_ss x1]
       · rw [_ss x2]
         · simp
         · intro x2' _ hne;have:(w,u,(x1,x2'))≠(w,u,(x1,x2)):= fun h=>hne (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2;simp [this]
         · exact _nu
       · intro x1' _ hne;refine _sz (fun x2' _=>?_)
         have:(w,u,(x1',x2'))≠(w,u,(x1,x2)):= fun h=>hne (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1;simp [this]
       · exact _nu
     · intro u' _ hne;refine _sz (fun v _=>_sz (fun x1' _=>
         _sz (fun x2' _=>?_)))
       have:(w,u',(x1',x2'))≠(w,u,(x1,x2)):=fun h=>hne (Prod.mk.inj (Prod.mk.inj h).2).1;simp [this]
     · exact _nu
   · intro w' _ hne;refine _sz (fun u' _=>_sz (fun v _=>
       _sz (fun x1' _=>_sz (fun x2' _=>?_))))
     have:(w',u',(x1',x2'))≠(w,u,(x1,x2)):=fun h=>hne (Prod.mk.inj h).1;simp [this]
   · exact _nu
 have g9:∀ w v x1 x2,PV (w,v,(x1,x2))=∑ u:Fin kU,P2 (w,u,v,(x1,x2)):=by
   intro w v x1 x2;simp only [PV,push,_sp]
   rw [_ss w]
   · refine _sr (fun u _=>?_)
     rw [_ss v]
     · rw [_ss x1]
       · rw [_ss x2]
         · simp
         · intro x2' _ hne;have:(w,v,(x1,x2'))≠(w,v,(x1,x2)):= fun h=>hne (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2;simp [this]
         · exact _nu
       · intro x1' _ hne;refine _sz (fun x2' _=>?_)
         have:(w,v,(x1',x2'))≠(w,v,(x1,x2)):= fun h=>hne (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1;simp [this]
       · exact _nu
     · intro v' _ hne;refine _sz (fun x1' _=>_sz (fun x2' _=>?_))
       have:(w,v',(x1',x2'))≠(w,v,(x1,x2)):=fun h=>hne (Prod.mk.inj (Prod.mk.inj h).2).1;simp [this]
     · exact _nu
   · intro w' _ hne;refine _sz (fun u _=>_sz (fun v' _=>
       _sz (fun x1' _=>_sz (fun x2' _=>?_))))
     have:(w',v',(x1',x2'))≠(w,v,(x1,x2)):=fun h=>hne (Prod.mk.inj h).1;simp [this]
   · exact _nu
 have k0:push (fun z=>((z.1.1,z.1.2.1),z.2.1)) j2 = fun z=> ∑ x1:O,∑ x2:O,PU (z.1.1,z.1.2,(x1,x2))*KY x1 z.2.1*KY x2 z.2.2:=by
   funext ⟨⟨w,u⟩,⟨y1,y2⟩⟩;simp only [push,j2,qm,_sp]
   rw [_ss w]
   · rw [_ss u]
     · trans ∑ v:Fin kV,∑ x1:O,∑ x2:O,P2 (w,u,v,(x1,x2))*KY x1 y1*KY x2 y2
       · refine _sr (fun v _=>_sr (fun x1 _=>
           _sr (fun x2 _=>?_)))
         rw [_ss y1]
         · rw [_ss y2]
           · simp only [↓reduceIte];dsimp [KY]
             trans ∑ z1:O,(P2 (w,u,v,(x1,x2))*W x1 (y1,z1)) * ∑ z2:O,W x2 (y2,z2)
             · refine _sr (fun z1 _=> by rw [_ms];refine _sr (fun z2 _=> by ring))
             · rw [← _sm,← _ms]
           · intro y2' _ hne;refine _sz (fun _ _=>_sz (fun _ _=>?_))
             have:((w,u),(y1,y2'))≠((w,u),(y1,y2)):=fun h=>hne (Prod.mk.inj (Prod.mk.inj h).2).2;simp [this]
           · exact _nu
         · intro y1' _ hne;refine _sz (fun y2' _=>_sz (fun _ _=>_sz (fun _ _=>?_)))
           have:((w,u),(y1',y2'))≠((w,u),(y1,y2)):=fun h=>hne (Prod.mk.inj (Prod.mk.inj h).2).1;simp [this]
         · exact _nu
       · rw [_cm];refine _sr (fun x1 _=>?_)
         rw [_cm];refine _sr (fun x2 _=>?_)
         rw [g8 w u x1 x2,_sm,_sm]
     · intro u' _ hne;refine _sz (fun _ _=>_sz (fun _ _=>_sz (fun _ _=>
         _sz (fun _ _=>_sz (fun _ _=>_sz (fun _ _=>_sz (fun _ _=> by simp [hne])))))))
     · exact _nu
   · intro w' _ hne;refine _sz (fun _ _=>_sz (fun _ _=>_sz (fun _ _=>
       _sz (fun _ _=>_sz (fun _ _=>_sz (fun _ _=>_sz (fun _ _=>
       _sz (fun _ _=> by simp [hne]))))))))
   · exact _nu
 have k3:push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) j2 = fun z=> ∑ x1:O,∑ x2:O,PV (z.1.1,z.1.2,(x1,x2))*KZ x1 z.2.1*KZ x2 z.2.2:=by
   funext ⟨⟨w,v⟩,⟨z1,z2⟩⟩;simp only [push,j2,qm,_sp]
   rw [_ss w]
   · trans ∑ u:Fin kU,∑ x1:O,∑ x2:O,P2 (w,u,v,(x1,x2))*KZ x1 z1*KZ x2 z2
     · refine _sr (fun u _=>?_)
       rw [_ss v]
       · refine _sr (fun x1 _=>_sr (fun x2 _=>?_))
         trans ∑ y1:O,∑ y2:O,P2 (w,u,v,(x1,x2))*(W x1 (y1,z1)*W x2 (y2,z2))
         · refine _sr (fun y1 _=>_sr (fun y2 _=>?_))
           rw [_ss z1]
           · rw [_ss z2]
             · simp
             · intro z2' _ hne;simp [hne]
             · exact _nu
           · intro z1' _ hne;refine _sz (fun _ _=> by simp [hne])
           · exact _nu
         · dsimp [KZ]
           trans ∑ y1:O,(P2 (w,u,v,(x1,x2))*W x1 (y1,z1)) * ∑ y2:O,W x2 (y2,z2)
           · refine _sr (fun y1 _=> by rw [_ms];refine _sr (fun y2 _=> by ring))
           · rw [← _sm,← _ms]
       · intro v' _ hne;refine _sz (fun _ _=>_sz (fun _ _=>_sz (fun _ _=>
           _sz (fun _ _=>_sz (fun _ _=>_sz (fun _ _=> by simp [hne]))))))
       · exact _nu
     · rw [_cm];refine _sr (fun x1 _=>?_)
       rw [_cm];refine _sr (fun x2 _=>?_)
       rw [g9 w v x1 x2,_sm,_sm]
   · intro w' _ hne;refine _sz (fun _ _=>_sz (fun _ _=>_sz (fun _ _=>
       _sz (fun _ _=>_sz (fun _ _=>_sz (fun _ _=>_sz (fun _ _=>
       _sz (fun _ _=> by simp [hne]))))))))
   · exact _nu
 let e3:(O×Fin N)->(O ⊕ Fin (N+1))->G:=fun xk s=>
   match s with | Sum.inl y=>e*KY xk.1 y | Sum.inr r=>(1-e)*if g0 N xk=r then 1 else 0
 let e4:(O×Fin N)->(O ⊕ Fin (N+1))->G:=fun xk s=>
   match s with | Sum.inl z=>e*KZ xk.1 z | Sum.inr r=>(1-e)*if g0 N xk=r then 1 else 0
 let a:((Fin kW×(Fin N×Fin N))×Fin kU)×((O ⊕ Fin (N+1))×(O ⊕ Fin (N+1)))->G:=
   fun z=> ∑ x1:O,∑ x2:O,(PU (z.1.1.1,z.1.2,(x1,x2))/((N:G)*(N:G))) *e3 (x1,z.1.1.2.1) z.2.1*e3 (x2,z.1.1.2.2) z.2.2
 let b:((Fin kW×(Fin N×Fin N))×Fin kV)×((O ⊕ Fin (N+1))×(O ⊕ Fin (N+1)))->G:=
   fun z=> ∑ x1:O,∑ x2:O,(PV (z.1.1.1,z.1.2,(x1,x2))/((N:G)*(N:G))) *e4 (x1,z.1.1.2.1) z.2.1*e4 (x2,z.1.1.2.2) z.2.2
 have g1:push (fun z=>((z.1.1,z.1.2.1),z.2.1)) i = push (Equiv.prodCongr (Equiv.prodCongr eQ (Equiv.refl (Fin kU))) (Equiv.refl _)) a:=by
   funext ⟨⟨q,u⟩,⟨s1,s2⟩⟩
   rw [zb]
   rcases hwk:eQ.symm q with ⟨w,k1,k2⟩
   simp only [push,i,v2,qm,_sp]
   rw [_ss q]
   · rw [_ss u]
     · trans ∑ v:Fin kV,∑ x1:O,∑ x2:O,(P2 (w,u,v,(x1,x2))/((N:G)*(N:G)))*e3 (x1,k1) s1*e3 (x2,k2) s2
       · refine _sr (fun v _=>_sr (fun x1 _=>?_))
         rw [_ss k1]
         · refine _sr (fun x2 _=>?_)
           rw [_ss k2]
           · rw [_ss s1]
             · rw [_ss s2]
               · simp only [↓reduceIte,k,hwk,and_self]
                 trans (P2 (w,u,v,(x1,x2))/((N:G)*(N:G))) *(∑ z1:O ⊕ Fin (N+1),Ws (x1,k1) (s1,z1)) *(∑ z2:O ⊕ Fin (N+1),Ws (x2,k2) (s2,z2))
                 · trans ∑ z1:O ⊕ Fin (N+1),((P2 (w,u,v,(x1,x2))/((N:G)*(N:G)))*Ws (x1,k1) (s1,z1)) *∑ z2:O ⊕ Fin (N+1),Ws (x2,k2) (s2,z2)
                   · refine _sr (fun z1 _=> by rw [_ms];refine _sr (fun z2 _=> by ring))
                   · rw [← _sm,← _ms]
                 · rw [u8,u8]
               · intro s2' _ hne;refine _sz (fun _ _=>_sz (fun _ _=> by simp [hne]))
               · exact _nu
             · intro s1' _ hne;refine _sz (fun _ _=>_sz (fun _ _=>_sz (fun _ _=> by simp [hne])))
             · exact _nu
           · intro k2' _ hne;refine _sz (fun _ _=>_sz (fun _ _=>
               _sz (fun _ _=>_sz (fun _ _=> by simp [k,hwk,hne]))))
           · exact _nu
         · intro k1' _ hne;refine _sz (fun _ _=>_sz (fun _ _=>
             _sz (fun _ _=>_sz (fun _ _=>_sz (fun _ _=>
             _sz (fun _ _=> by simp [k,hwk,hne]))))))
         · exact _nu
       · dsimp [a];simp only [Equiv.prodCongr_apply,Equiv.refl_apply,Prod.map_apply,hwk];rw [_cm];refine _sr (fun x1 _=>?_)
         rw [_cm];refine _sr (fun x2 _=>?_)
         rw [g8 w u x1 x2,_sd,_sm,_sm]
     · intro u' _ hne;refine _sz (fun _ _=>_sz (fun _ _=>_sz (fun _ _=>
         _sz (fun _ _=>_sz (fun _ _=>_sz (fun _ _=>
         _sz (fun _ _=>_sz (fun _ _=>_sz (fun _ _=> by simp [hne])))))))))
     · exact _nu
   · intro q' _ hne;refine _sz (fun _ _=>_sz (fun _ _=>_sz (fun _ _=>
       _sz (fun _ _=>_sz (fun _ _=>_sz (fun _ _=>
       _sz (fun _ _=>_sz (fun _ _=>_sz (fun _ _=>
       _sz (fun _ _=> by simp [hne]))))))))))
   · exact _nu
 have g2:push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) i = push (Equiv.prodCongr (Equiv.prodCongr eQ (Equiv.refl (Fin kV))) (Equiv.refl _)) b:=by
   funext ⟨⟨q,v⟩,⟨s1,s2⟩⟩
   rw [zb]
   rcases hwk:eQ.symm q with ⟨w,k1,k2⟩
   simp only [push,i,v2,qm,_sp]
   rw [_ss q]
   · trans ∑ u:Fin kU,∑ x1:O,∑ x2:O,(P2 (w,u,v,(x1,x2))/((N:G)*(N:G)))*e4 (x1,k1) s1*e4 (x2,k2) s2
     · refine _sr (fun u _=>?_)
       rw [_ss v]
       · refine _sr (fun x1 _=>?_)
         rw [_ss k1]
         · refine _sr (fun x2 _=>?_)
           rw [_ss k2]
           · trans ∑ y1:O ⊕ Fin (N+1),∑ y2:O ⊕ Fin (N+1),(P2 (w,u,v,(x1,x2))/((N:G)*(N:G)))*(Ws (x1,k1) (y1,s1)*Ws (x2,k2) (y2,s2))
             · refine _sr (fun y1 _=>_sr (fun y2 _=>?_))
               rw [_ss s1]
               · rw [_ss s2]
                 · simp [k,hwk]
                 · intro s2' _ hne;simp [hne]
                 · exact _nu
               · intro s1' _ hne;refine _sz (fun _ _=> by simp [hne])
               · exact _nu
             · trans (P2 (w,u,v,(x1,x2))/((N:G)*(N:G))) *(∑ y1:O ⊕ Fin (N+1),Ws (x1,k1) (y1,s1)) *(∑ y2:O ⊕ Fin (N+1),Ws (x2,k2) (y2,s2))
               · trans ∑ y1:O ⊕ Fin (N+1),((P2 (w,u,v,(x1,x2))/((N:G)*(N:G)))*Ws (x1,k1) (y1,s1)) *∑ y2:O ⊕ Fin (N+1),Ws (x2,k2) (y2,s2)
                 · refine _sr (fun y1 _=> by rw [_ms];refine _sr (fun y2 _=> by ring))
                 · rw [← _sm,← _ms]
               · rw [u9,u9]
           · intro k2' _ hne;refine _sz (fun _ _=>_sz (fun _ _=>
               _sz (fun _ _=>_sz (fun _ _=> by simp [k,hwk,hne]))))
           · exact _nu
         · intro k1' _ hne;refine _sz (fun _ _=>_sz (fun _ _=>
             _sz (fun _ _=>_sz (fun _ _=>_sz (fun _ _=>
             _sz (fun _ _=> by simp [k,hwk,hne]))))))
         · exact _nu
       · intro v' _ hne;refine _sz (fun _ _=>_sz (fun _ _=>_sz (fun _ _=>
           _sz (fun _ _=>_sz (fun _ _=>_sz (fun _ _=>
           _sz (fun _ _=>_sz (fun _ _=> by simp [hne]))))))))
       · exact _nu
     · dsimp [b];simp only [Equiv.prodCongr_apply,Equiv.refl_apply,Prod.map_apply,hwk];rw [_cm];refine _sr (fun x1 _=>?_)
       rw [_cm];refine _sr (fun x2 _=>?_)
       rw [g9 w v x1 x2,_sd,_sm,_sm]
   · intro q' _ hne;refine _sz (fun _ _=>_sz (fun _ _=>_sz (fun _ _=>
       _sz (fun _ _=>_sz (fun _ _=>_sz (fun _ _=>
       _sz (fun _ _=>_sz (fun _ _=>_sz (fun _ _=>
       _sz (fun _ _=> by simp [hne]))))))))))
   · exact _nu
 have v0:z9 (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) i)=z9 a:=by
   rw [g1];dsimp [z9]
   have h1:o (push Prod.fst (push (Equiv.prodCongr (Equiv.prodCongr eQ (Equiv.refl (Fin kU))) (Equiv.refl _)) a)) = o (push Prod.fst a):=by
     rw [T];have:push (Prod.fst ∘ ⇑(Equiv.prodCongr (Equiv.prodCongr eQ (Equiv.refl (Fin kU))) (Equiv.refl ((O ⊕ Fin (N+1))×(O ⊕ Fin (N+1)))))) a = push (Equiv.prodCongr eQ (Equiv.refl (Fin kU))) (push Prod.fst a):=(by rw [T];rfl);rw [this,qa]
   have h2:push Prod.snd (push (Equiv.prodCongr (Equiv.prodCongr eQ (Equiv.refl (Fin kU))) (Equiv.refl _)) a) = push Prod.snd a:=by rw [T];rfl
   rw [h1,h2,qa]
 have v1:z9 (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) i)=z9 b:=by
   rw [g2];dsimp [z9]
   have h1:o (push Prod.fst (push (Equiv.prodCongr (Equiv.prodCongr eQ (Equiv.refl (Fin kV))) (Equiv.refl _)) b)) = o (push Prod.fst b):=by
     rw [T];have:push (Prod.fst ∘ ⇑(Equiv.prodCongr (Equiv.prodCongr eQ (Equiv.refl (Fin kV))) (Equiv.refl ((O ⊕ Fin (N+1))×(O ⊕ Fin (N+1)))))) b = push (Equiv.prodCongr eQ (Equiv.refl (Fin kV))) (push Prod.fst b):=(by rw [T];rfl);rw [this,qa]
   have h2:push Prod.snd (push (Equiv.prodCongr (Equiv.prodCongr eQ (Equiv.refl (Fin kV))) (Equiv.refl _)) b) = push Prod.snd b:=by rw [T];rfl
   rw [h1,h2,qa]
 have u1:zl (push (fun z=>(z.1.2.1,z.2.1,z.1.1)) i)=zl (ql a):=by
   let eC:(Fin kU×((O ⊕ Fin (N+1))×(O ⊕ Fin (N+1)))×(Fin kW×(Fin N×Fin N))) ≃
       (Fin kU×((O ⊕ Fin (N+1))×(O ⊕ Fin (N+1)))×Fin (kW*(N*N))):=
     Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) eQ)
   have hp:push (fun z=>(z.1.2.1,z.2.1,z.1.1)) i=push eC (ql a):=by
     let h4:((Fin (kW*(N*N))×Fin kU)×((O ⊕ Fin (N+1))×(O ⊕ Fin (N+1)))) ≃
         (Fin kU×((O ⊕ Fin (N+1))×(O ⊕ Fin (N+1)))×Fin (kW*(N*N))):=
       { toFun:=fun t=>(t.1.2,t.2,t.1.1)
         invFun:=fun t=>((t.2.2,t.1),t.2.1)
         left_inv:=fun _=>rfl
         right_inv:=fun _=>rfl }
     have h1:push (fun z=>(z.1.2.1,z.2.1,z.1.1)) i = push h4 (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) i):=(by rw [T];rfl);rw [h1,g1]
     funext ⟨u,s,q⟩;rw [zb,zb,zb];rfl
   rw [hp];dsimp [zl]
   have h1:o (push (fun t=>(t.1,t.2.2)) (push eC (ql a))) = o (push (fun t=>(t.1,t.2.2)) (ql a)):=by
     rw [T];have:push ((fun t:Fin kU×((O ⊕ Fin (N+1))×(O ⊕ Fin (N+1)))×Fin (kW*(N*N))=>(t.1,t.2.2)) ∘ eC) (ql a) = push (Equiv.prodCongr (Equiv.refl (Fin kU)) eQ) (push (fun t=>(t.1,t.2.2)) (ql a)):=(by rw [T];rfl);rw [this,qa]
   have h2:o (push (fun t=>(t.2.1,t.2.2)) (push eC (ql a))) = o (push (fun t=>(t.2.1,t.2.2)) (ql a)):=by
     rw [T];have:push ((fun t:Fin kU×((O ⊕ Fin (N+1))×(O ⊕ Fin (N+1)))×Fin (kW*(N*N))=>(t.2.1,t.2.2)) ∘ eC) (ql a) = push (Equiv.prodCongr (Equiv.refl _) eQ) (push (fun t=>(t.2.1,t.2.2)) (ql a)):=(by rw [T];rfl);rw [this,qa]
   have h3:o (push (fun t=>t.2.2) (push eC (ql a))) = o (push (fun t=>t.2.2) (ql a)):=by
     rw [T];have:push ((fun t:Fin kU×((O ⊕ Fin (N+1))×(O ⊕ Fin (N+1)))×Fin (kW*(N*N))=>t.2.2) ∘ eC) (ql a) = push eQ (push (fun t=>t.2.2) (ql a)):=(by rw [T];rfl);rw [this,qa]
   rw [h1,h2,h3,qa]
 have u2:zl (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) i)=zl (ql b):=by
   let eC:(Fin kV×((O ⊕ Fin (N+1))×(O ⊕ Fin (N+1)))×(Fin kW×(Fin N×Fin N))) ≃
       (Fin kV×((O ⊕ Fin (N+1))×(O ⊕ Fin (N+1)))×Fin (kW*(N*N))):=
     Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) eQ)
   have hp:push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) i=push eC (ql b):=by
     let h4:((Fin (kW*(N*N))×Fin kV)×((O ⊕ Fin (N+1))×(O ⊕ Fin (N+1)))) ≃
         (Fin kV×((O ⊕ Fin (N+1))×(O ⊕ Fin (N+1)))×Fin (kW*(N*N))):=
       { toFun:=fun t=>(t.1.2,t.2,t.1.1)
         invFun:=fun t=>((t.2.2,t.1),t.2.1)
         left_inv:=fun _=>rfl
         right_inv:=fun _=>rfl }
     have h1:push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) i = push h4 (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) i):=(by rw [T];rfl);rw [h1,g2]
     funext ⟨v,s,q⟩;rw [zb,zb,zb];rfl
   rw [hp];dsimp [zl]
   have h1:o (push (fun t=>(t.1,t.2.2)) (push eC (ql b))) = o (push (fun t=>(t.1,t.2.2)) (ql b)):=by
     rw [T];have:push ((fun t:Fin kV×((O ⊕ Fin (N+1))×(O ⊕ Fin (N+1)))×Fin (kW*(N*N))=>(t.1,t.2.2)) ∘ eC) (ql b) = push (Equiv.prodCongr (Equiv.refl (Fin kV)) eQ) (push (fun t=>(t.1,t.2.2)) (ql b)):=(by rw [T];rfl);rw [this,qa]
   have h2:o (push (fun t=>(t.2.1,t.2.2)) (push eC (ql b))) = o (push (fun t=>(t.2.1,t.2.2)) (ql b)):=by
     rw [T];have:push ((fun t:Fin kV×((O ⊕ Fin (N+1))×(O ⊕ Fin (N+1)))×Fin (kW*(N*N))=>(t.2.1,t.2.2)) ∘ eC) (ql b) = push (Equiv.prodCongr (Equiv.refl _) eQ) (push (fun t=>(t.2.1,t.2.2)) (ql b)):=(by rw [T];rfl);rw [this,qa]
   have h3:o (push (fun t=>t.2.2) (push eC (ql b))) = o (push (fun t=>t.2.2) (ql b)):=by
     rw [T];have:push ((fun t:Fin kV×((O ⊕ Fin (N+1))×(O ⊕ Fin (N+1)))×Fin (kW*(N*N))=>t.2.2) ∘ eC) (ql b) = push eQ (push (fun t=>t.2.2) (ql b)):=(by rw [T];rfl);rw [this,qa]
   rw [h1,h2,h3,qa]
 have g5:push (fun z=>(z.1.2.1,z.2.1,z.1.1)) j2 = ql (fun z:(Fin kW×Fin kU)×(O×O)=>
       ∑ x1:O,∑ x2:O,PU (z.1.1,z.1.2,(x1,x2))*KY x1 z.2.1*KY x2 z.2.2):=by
   rw [← k0]
   let h4:((Fin kW×Fin kU)×(O×O)) ≃ (Fin kU×(O×O)×Fin kW):=
     { toFun:=fun t=>(t.1.2,t.2,t.1.1)
       invFun:=fun t=>((t.2.2,t.1),t.2.1)
       left_inv:=fun _=>rfl
       right_inv:=fun _=>rfl }
   have h1:push (fun z=>(z.1.2.1,z.2.1,z.1.1)) j2 = push h4 (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) j2):=by rw [T];rfl
   rw [h1];funext t;rw [zb];rfl
 have g6:push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) j2 = ql (fun z:(Fin kW×Fin kV)×(O×O)=>
       ∑ x1:O,∑ x2:O,PV (z.1.1,z.1.2,(x1,x2))*KZ x1 z.2.1*KZ x2 z.2.2):=by
   rw [← k3]
   let h4:((Fin kW×Fin kV)×(O×O)) ≃ (Fin kV×(O×O)×Fin kW):=
     { toFun:=fun t=>(t.1.2,t.2,t.1.1)
       invFun:=fun t=>((t.2.2,t.1),t.2.1)
       left_inv:=fun _=>rfl
       right_inv:=fun _=>rfl }
   have h1:push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) j2 = push h4 (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) j2):=by rw [T];rfl
   rw [h1];funext t;rw [zb];rfl
 have u0:zl (push (fun t=>(t.2.1,t.2.2.1,t.1)) k)=IUV_W:=by
   let eC:(Fin kU×Fin kV×(Fin kW×(Fin N×Fin N))) ≃ (Fin kU×Fin kV×Fin (kW*(N*N))):=
     Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) eQ)
   let h5:Fin kU×Fin kV×(Fin kW×(Fin N×Fin N))->G:=
     fun t=>push (fun s=>(s.2.1,s.2.2.1,s.1)) P2 (t.1,t.2.1,t.2.2.1)/(Fintype.card (Fin N×Fin N):G)
   have e8:push (fun t=>(t.2.1,t.2.2.1,t.1)) k=push eC h5:=by
     funext ⟨u,v,q⟩;rw [zb];rcases hwk:eQ.symm q with ⟨w,k1,k2⟩;simp only [push,_sp];rw [_ss q]
     · rw [_ss u]
       · rw [_ss v]
         · trans ∑ x1:O,∑ x2:O,P2 (w,u,v,(x1,x2))/((N:G)*(N:G))
           · refine _sr (fun x1 _=>?_)
             rw [_ss k1]
             · refine _sr (fun x2 _=>?_)
               rw [_ss k2]
               · simp [k,hwk]
               · intro k2' _ hne;simp [k,hwk,hne]
               · exact _nu
             · intro k1' _ hne;refine _sz (fun _ _=>_sz (fun _ _=> by simp [k,hwk,hne]))
             · exact _nu
           · symm
             change push (fun s=>(s.2.1,s.2.2.1,s.1)) P2 (u,v,(eQ.symm q).1)/(Fintype.card (Fin N×Fin N):G)=_
             rw [hwk,u5];simp only [push,_sp];rw [_ss w]
             · rw [_ss u]
               · rw [_ss v]
                 · simp only [↓reduceIte,_sd]
                 · intro v' _ hne;refine _sz (fun _ _=>_sz (fun _ _=> by simp [hne]))
                 · exact _nu
               · intro u' _ hne;refine _sz (fun _ _=>_sz (fun _ _=>_sz (fun _ _=> by simp [hne])))
               · exact _nu
             · intro w' _ hne;refine _sz (fun _ _=>_sz (fun _ _=>
                 _sz (fun _ _=>_sz (fun _ _=> by simp [hne]))))
             · exact _nu
         · intro v' _ hne;refine _sz (fun _ _=>_sz (fun _ _=>
             _sz (fun _ _=>_sz (fun _ _=> by simp [hne]))))
         · exact _nu
       · intro u' _ hne;refine _sz (fun _ _=>_sz (fun _ _=>
           _sz (fun _ _=>_sz (fun _ _=>_sz (fun _ _=> by simp [hne])))))
       · exact _nu
     · intro q' _ hne;refine _sz (fun _ _=>_sz (fun _ _=>
         _sz (fun _ _=>_sz (fun _ _=>_sz (fun _ _=>
         _sz (fun _ _=> by simp [hne]))))))
     · exact _nu
   rw [e8]
   have u3:zl (push eC h5)=zl h5:=by
     dsimp [zl]
     have h1:o (push (fun t=>(t.1,t.2.2)) (push eC h5))=o (push (fun t=>(t.1,t.2.2)) h5):=by
       rw [T];have:push ((fun t:Fin kU×Fin kV×Fin (kW*(N*N))=>(t.1,t.2.2)) ∘ eC) h5 = push (Equiv.prodCongr (Equiv.refl (Fin kU)) eQ) (push (fun t=>(t.1,t.2.2)) h5):=(by rw [T];rfl);rw [this,qa]
     have h2:o (push (fun t=>(t.2.1,t.2.2)) (push eC h5))=o (push (fun t=>(t.2.1,t.2.2)) h5):=by
       rw [T];have:push ((fun t:Fin kU×Fin kV×Fin (kW*(N*N))=>(t.2.1,t.2.2)) ∘ eC) h5 = push (Equiv.prodCongr (Equiv.refl (Fin kV)) eQ) (push (fun t=>(t.2.1,t.2.2)) h5):=(by rw [T];rfl);rw [this,qa]
     have h3:o (push (fun t=>t.2.2) (push eC h5))=o (push (fun t=>t.2.2) h5):=by
       rw [T];have:push ((fun t:Fin kU×Fin kV×Fin (kW*(N*N))=>t.2.2) ∘ eC) h5 = push eQ (push (fun t=>t.2.2) h5):=(by rw [T];rfl);rw [this,qa]
     rw [h1,h2,h3,qa]
   rw [u3]
   exact xg (qk u4)
 refine xp a1 a2 (_dn hS0 (_lo g4)) ?_ ?_
 · rw [z7,zp,zp];rw [show z9 (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) i)/log 2 +zl (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) i)/log 2 -zl (push (fun t=>(t.2.1,t.2.2.1,t.1)) k)/log 2 = (z9 (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) i) +zl (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) i) -zl (push (fun t=>(t.2.1,t.2.2.1,t.1)) k))/log 2 by ring]
   refine _dl ?_ (_lo g4)
   rw [v0,u2,u0]
   have e5:e*e*min L0 L1<=e*e*L0:= _ml (min_le_left L0 L1) (_mn h0 h0)
   have hU:=h7.1;have hV:=h8.2
   rw [← k0] at hU;rw [← g6] at hV
   dsimp only [S_nat,L0] at e5 ⊢
   linarith
 · rw [zp,z7,zp];rw [show zl (push (fun z=>(z.1.2.1,z.2.1,z.1.1)) i)/log 2 +z9 (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) i)/log 2 -zl (push (fun t=>(t.2.1,t.2.2.1,t.1)) k)/log 2 = (zl (push (fun z=>(z.1.2.1,z.2.1,z.1.1)) i) +z9 (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) i) -zl (push (fun t=>(t.2.1,t.2.2.1,t.1)) k))/log 2 by ring]
   refine _dl ?_ (_lo g4)
   rw [u1,v1,u0]
   have e6:e*e*min L0 L1<=e*e*L1:= _ml (min_le_right L0 L1) (_mn h0 h0)
   have hU:=h7.2;have hV:=h8.1
   rw [← g5] at hU;rw [← k3] at hV
   dsimp only [S_nat,L1] at e6 ⊢
   linarith
theorem qb5 {W:O->O×O->G} (hW:IsBC W) {KY KZ:O->O->G} (a8:∀ x y,KY x y=∑ z:O,W x (y,z)) (a9:∀ x z,KZ x z=∑ y:O,W x (y,z)) (u7:∀ x y,0<KY x y) (e6:∀ x y,KZ x y=KY (qu x) y) {a:O->G} (e7:∀ x,a (qu x)=a x) {B0:G} (u8:∀ (kU kV:ℕ) (R:Fin kU×Fin kV×O->G),qf R->qo KY KZ a R<=B0) {e:O->G} (h4:qf e) (h6:0<e 0) (u9:0<e 1) (b0:e 1=e 2) (hc :
    let qY_s:=qb KY e
    let qZ_s:=qb KZ e
    let gx:O->G:=fun x=>
     -(1/2:G)*(∑ y:O,KY x y*log (qY_s y)) -
     (1/2:G)*(∑ y:O,KZ x y*log (qZ_s y))-a x
    0<gx 1-gx 0)
  {kW kU kV:ℕ} {P2:Fin kW×Fin kU×Fin kV×(O×O)->G} (b9:qf P2)
  (c0:push (fun t=>t.2.2.2.1) P2=e)
  (c1:push (fun t=>t.2.2.2.2) P2=e)
  (b1 :
    let j2:(Fin kW×Fin kU×Fin kV×(O×O))×((O×O)×(O×O))->G:=
     fun z=>P2 z.1*qm W z.1.2.2.2 z.2
    let IUV_W:=zl (push (fun t=>(t.2.1,t.2.2.1,t.1)) P2)
    let L0:=z9 (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) j2) +
        zl (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) j2)-IUV_W
    let L1:=zl (push (fun z=>(z.1.2.1,z.2.1,z.1.1)) j2) +
        z9 (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) j2)-IUV_W
    2*kc KY KZ a B0 e < min L0 L1) :
  ¬ (type_of% @OMA.S_itp_broadcast_channel.main):=by
 let qY_s:=qb KY e
 let qZ_s:=qb KZ e
 let gx:O->G:=fun x=>
  -(1/2:G)*(∑ y:O,KY x y*log (qY_s y)) -
  (1/2:G)*(∑ y:O,KZ x y*log (qZ_s y))-a x
 let c:G:=gx 1-gx 0
 have g5:0<c:=hc
 let j2:(Fin kW×Fin kU×Fin kV×(O×O))×((O×O)×(O×O))->G:=
  fun z=>P2 z.1*qm W z.1.2.2.2 z.2
 let IUV_W:=zl (push (fun t=>(t.2.1,t.2.2.1,t.1)) P2)
 let L0:=z9 (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) j2) +
       zl (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) j2)-IUV_W
 let L1:=zl (push (fun z=>(z.1.2.1,z.2.1,z.1.1)) j2) +
       z9 (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) j2)-IUV_W
 let h:=min L0 L1
 let UB:=kc KY KZ a B0 e
 let k:G:=h-2*UB
 have g4:0<k:=sub_pos.mpr b1
 let K:G:=2 * |h-UB| + |h| + 2 * |zn (e 0)| + 2 * |IUV_W| + |log 4| + 1
 have u2:0<K:=by dsimp [K];positivity
 have b5:e 0+e 1+e 2=1:=by
  have:=h4.2;rw [_f3] at this;exact this
 have u0:0<1-e 0:=by linarith
 let M:G:=max 2 (Real.exp (log (e 0)-log (1-e 0)+c*(2*K/k+1)))
 obtain ⟨N,e4⟩:=exists_nat_gt M
 have c7:(2:G)<(N:G):=lt_of_le_of_lt (le_max_left _ _) e4
 have b2:1<=N:=by
  have:(1:G)<(N:G):=by linarith
  exact Nat.succ_le_of_lt (by exact_mod_cast (show (0:G)<(N:G) by linarith))
 have b6:(0:G)<(N:G):=by linarith
 have c2:log (e 0)-log (1-e 0)+c*(2*K/k+1)<log (N:G):=by
  have v0:Real.exp (log (e 0)-log (1-e 0)+c*(2*K/k+1))<(N:G):= lt_of_le_of_lt (le_max_right _ _) e4
  have:=Real.log_lt_log (Real.exp_pos _) v0
  rwa [Real.log_exp] at this
 let DN:G:=log (N:G)-log (e 0)+log (1-e 0)
 have b7:c*(2*K/k+1)<DN:=by dsimp [DN];linarith
 have g8:0<DN:=by
  have:0<c*(2*K/k+1):=mul_pos g5 (by positivity)
  linarith
 let v:G:=DN/(DN+c)
 have i:0<DN+c:=by linarith
 have u1:0<=v:=_dn (_lo g8) (_lo i)
 have v1:v<=1:=(div_le_one i).mpr (by linarith)
 let b:G:=1-v
 have h0:b=c/(DN+c):=by
  dsimp [b,v];rw [one_sub_div (_ng i)];congr 1;ring
 have h5:0<b:=by rw [h0];exact _dp g5 i
 have g9:b<1:=by rw [h0];exact (div_lt_one i).mpr (by linarith)
 have e5:b*K<k/2:=by
  have h1:c*(2*K/k)<DN+c:=by
    have:c*(2*K/k)<c*(2*K/k+1):=(by nlinarith);linarith
  have h2:c/(DN+c)<k/(2*K):=by
    rw [div_lt_div_iff₀ i (by positivity)]
    have h3:c*(2*K)=c*(2*K/k)*k:=(by field_simp [_ng g4]);rw [h3,mul_comm k (DN+c)];exact mul_lt_mul_of_pos_right h1 g4
  rw [h0]
  calc (c/(DN+c))*K<(k/(2*K))*K:=mul_lt_mul_of_pos_right h2 u2
    _ = k/2:=by field_simp [_ng u2]
 let j:G:=v*UB+b*(zn (e 0)+e 0*log (N:G))
 let h7:G:=v*v*h+2*b*e 0*log (N:G) -
  (1-v*v)*IUV_W-b*b*log 4
 have u4:2*j<h7:=by
  have c3:h7-2*j = k-b*(2*(h-UB))+b*b*h -2*b*zn (e 0)-b*(2-b)*IUV_W-b*b*log 4:=by
    dsimp [h7,j,k,b];ring
  have q:0<=b:=_lo h5
  have u3:b*b<=b:=mul_le_of_le_one_right q (_lo g9)
  have c8:b*(2*(h-UB))<=b*(2 * |h-UB|):= _ml (_ml (le_abs_self _) (by norm_num)) q
  have c9:-(b * |h|)<=b*b*h:=by
    have h1:b*b*(-|h|)<=b*b*h:= _ml (neg_abs_le h) (_mn q q);have h2:b*b * |h| <= b * |h|:= _mr u3 (abs_nonneg h);linarith
  have d0:2*b*zn (e 0)<=b*(2 * |zn (e 0)|):=by
    have h1:=_ml (le_abs_self (zn (e 0))) (_mn (by norm_num:(0:G)<=2) q)
    linarith
  have d1:b*(2-b)*IUV_W<=b*(2 * |IUV_W|):=by
    have h1:b*(2-b)*IUV_W<=b*(2-b) * |IUV_W|:= _ml (le_abs_self IUV_W) (_mn q (by linarith))
    have h2:b*(2-b) * |IUV_W| <= b*2 * |IUV_W|:= _mr (_ml (by linarith) q) (abs_nonneg IUV_W)
    linarith
  have d2:b*b*log 4<=b * |log 4|:=by
    have h1:b*b*log 4<=b*b * |log 4|:= _ml (le_abs_self (log 4)) (_mn q q);have h2:b*b * |log 4| <= b * |log 4|:= _mr u3 (abs_nonneg (log 4));linarith
  have a7:k-b*K<=h7-2*j:=by
    have b8:b*K=b*(2 * |h-UB|)+b * |h| + b*(2 * |zn (e 0)|) +b*(2 * |IUV_W|)+b * |log 4| + b:=(by dsimp [K];ring);linarith
  linarith
 have e8:0<=UB:=by
  let P1:Fin 1×Fin 1×Fin 1×O->G:=fun t=>e t.2.2.2
  have e9:qf P1:=⟨fun t=>h4.1 _,by
    dsimp [P1];simp_rw [_sp];simpa using h4.2⟩
  have k0:(fun x y=> ∑ z:O,W x (y,z))=KY:=funext fun x=>funext fun y=>(a8 x y).symm
  have k1:(fun x z=> ∑ y:O,W x (y,z))=KZ:=funext fun x=>funext fun z=>(a9 x z).symm
  have g3:=wc hW a B0 (fun R hR=> by rw [k0,k1];exact u8 1 1 R hR) e9
  dsimp only at g3;rw [k0,k1] at g3
  have c4:push (fun t:Fin 1×Fin 1×Fin 1×O=>t.2.2.2) P1=e:=by
    funext x;dsimp [push,P1];simp_rw [_sp];simp
  rw [c4] at g3
  have v2:0<=q8 W P1:=by
    have a0:qf (fun z:(Fin 1×Fin 1×Fin 1×O)×(O×O)=>P1 z.1*W z.1.2.2.2 z.2):=by
     refine ⟨fun z=>_mn (e9.1 _) (hW.1 _ _),?_⟩
     rw [_sp];simp_rw [← _ms,hW.2,_mo];exact e9.2
    have b3:zl (push (fun t:Fin 1×Fin 1×Fin 1×O=>(t.2.1,t.2.2.1,t.1)) P1)=0:=by
     have h1:∀ (α:Type) [FT α] [Nonempty α] (r:α -> G),Fintype.card α=1->qf r->o r=0:=fun α _ _ r hc hr=> by
      have d3:0<=o r:=qbv hr;have g3:o r<=log (Fintype.card α:G):=ju hr;rw [hc,Nat.cast_one,Real.log_one] at g3;linarith
     have hp:=qk (f:=fun t:Fin 1×Fin 1×Fin 1×O=>(t.2.1,t.2.2.1,t.1)) e9;dsimp [zl];rw [h1 _ _ (by simp) (qk hp),h1 _ _ (by simp) (qk hp),h1 _ _ (by simp) hp,h1 _ _ (by simp) (qk hp)];ring
    dsimp [q8];rw [b3];have d4:=kh (qk (f:=fun z:(Fin 1×Fin 1×Fin 1×O)×(O×O)=>((z.1.1,z.1.2.1),z.2.1)) a0);have d5:=kh (qk (f:=fun z:(Fin 1×Fin 1×Fin 1×O)×(O×O)=>((z.1.1,z.1.2.2.1),z.2.2)) a0);have d6:=ww (qe (f:=fun z:(Fin 1×Fin 1×Fin 1×O)×(O×O)=>(z.1.2.1,z.2.1,z.1.1)) a0.1);have d7:=ww (qe (f:=fun z:(Fin 1×Fin 1×Fin 1×O)×(O×O)=>(z.1.2.2.1,z.2.2,z.1.1)) a0.1);linarith
  exact _lt v2 g3
 have a5:0<=j:=by
  have v3:0<=zn (e 0):=by
    dsimp [zn];have h1:0<=negMulLog (e 0):=Real.negMulLog_nonneg (_lo h6) (by linarith)
    have h2:0<=negMulLog (1-e 0):=Real.negMulLog_nonneg (_lo u0) (by linarith)
    linarith
  have u5:0<=log (N:G):=Real.log_nonneg (by linarith)
  dsimp [j]
  exact _an (_mn u1 e8) (_mn (_lo h5) (_an v3 (_mn (_lo h6) u5)))
 have c5:0<=h7:=by linarith
 obtain ⟨R₁,R₂,a1,a2⟩:=j9 hW b9 c0 c1 b2 u1 v1 c5
 let eX:(O×Fin N) ≃ Fin (3*N):=finProdFinEquiv
 let eY:(O ⊕ Fin (N+1)) ≃ Fin (3+(N+1)):=finSumFinEquiv
 let h8:Fin (3*N)->Fin (3+(N+1))×Fin (3+(N+1))->G:=
  fun x yz=>qz W N v (eX.symm x) (eY.symm yz.1,eY.symm yz.2)
 have b4:IsBC (qz W N v):=vo hW N u1 v1
 have e0:IsBC h8:=by
  refine ⟨fun x yz=>b4.1 _ _,fun x=>?_⟩
  dsimp [h8]
  exact (_fse (Equiv.prodCongr eY.symm eY.symm) _ _ (fun _=>rfl)).trans (b4.2 _)
 have c6:0<3*N:=by omega
 have e1:0<log 2:=_lp (by norm_num)
 let a6:((O×Fin N)×(O×Fin N)) ≃ Fin ((3*N)*(3*N)):=
  (Equiv.prodCongr eX eX).trans finProdFinEquiv
 let e2:((O ⊕ Fin (N+1))×(O ⊕ Fin (N+1))) ≃ Fin ((3+(N+1))*(3+(N+1))):=
  (Equiv.prodCongr eY eY).trans finProdFinEquiv
 have u6:ks h8 = fun x' yz'=>qm (qz W N v) (a6.symm x') (e2.symm yz'.1,e2.symm yz'.2):=by
  funext x' ⟨y',z'⟩
  dsimp [ks,h8,qm,a6,e2];rfl
 have k2:(R₁,R₂) ∈ martonInnerBound (ks h8):=by
  rw [u6,jf a6 e2 e2 (qm (qz W N v))]
  exact a2
 have k3:∀ (kQ kU kV:ℕ) (P:Fin kQ×Fin kU×Fin kV×Fin (3*N)->G),(∀ t,0<=P t)->(∑ t,P t=1)->
    let h9:(Fin kQ×Fin kU×Fin kV×Fin (3*N))×(Fin (3+(N+1))×Fin (3+(N+1)))->G:=
     fun z=>P z.1*h8 z.1.2.2.2 z.2
    let g6:=mi (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) h9)
    let g7:=mi (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) h9)
    let g0:=cmi (push (fun z=>(z.1.2.1,z.2.1,z.1.1)) h9)
    let g1:=cmi (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) h9)
    let g2:=cmi (push (fun t=>(t.2.1,t.2.2.1,t.1)) P)
    min (g6+g1-g2) (g0+g7-g2)<=j/log 2:=by
  intro kQ kU kV P hPnn hPsum h9 g6 g7 g0 g1 g2
  by_cases hneg:min (g6+g1-g2) (g0+g7-g2)<0
  · exact _lt (_lo hneg) (_dn a5 (_lo e1))
  · push Not at hneg
    obtain ⟨r1,r2,a3,a4⟩:=xp e0 ⟨hPnn,hPsum⟩ hneg (min_le_left _ _) (min_le_right _ _)
    have e3:(r1,r2) ∈ martonInnerBound (qz W N v):=by
     rw [← jf eX eY eY (qz W N v)];exact a4
    have g3:=k6 (vv hW a8 a9 u7 e6 e7 u8 h4 h6 u9 b0 b2 g5 g8) (r1,r2) e3;dsimp only at g3;rw [a3] at g3;exact g3
 refine jd c6 h8 e0 (j/log 2) k3 R₁ R₂ k2 ?_
 rw [a1]
 have h1:2*(j/log 2)=(2*j)/log 2:=by ring
 rw [h1]
 exact div_lt_div_of_pos_right u4 e1
def SC:Nat:=4294967296
def j5:Nat:=67108864
def Z0:Nat:=8589934592
def Z1:Nat:=137438953472
def k5:Nat:=2977044470
def xc:Nat:=2977044473
def jg (b:Nat):Nat:=(cond (_L 32 b) (cond (_L 48 b) (cond (_L 56 b) (cond (_L 60 b) (cond (_L 62 b) (cond (_L 63 b) 2943358252 2909405765) (cond (_L 61 b) 2875182737 2840684823)) (cond (_L 58 b) (cond (_L 59 b) 2805907570 2770846418) (cond (_L 57 b) 2735496694 2699853608))) (cond (_L 52 b) (cond (_L 54 b) (cond (_L 55 b) 2663912250 2627667586) (cond (_L 53 b) 2591114453 2554247555)) (cond (_L 50 b) (cond (_L 51 b) 2517061459 2479550590) (cond (_L 49 b) 2441709224 2403531486)))) (cond (_L 40 b) (cond (_L 44 b) (cond (_L 46 b) (cond (_L 47 b) 2365011342 2326142595) (cond (_L 45 b) 2286918877 2247333645)) (cond (_L 42 b) (cond (_L 43 b) 2207380173 2167051546) (cond (_L 41 b) 2126340651 2085240172))) (cond (_L 36 b) (cond (_L 38 b) (cond (_L 39 b) 2043742581 2001840129) (cond (_L 37 b) 1959524838 1916788493)) (cond (_L 34 b) (cond (_L 35 b) 1873622630 1830018527) (cond (_L 33 b) 1785967195 1741459364))))) (cond (_L 16 b) (cond (_L 24 b) (cond (_L 28 b) (cond (_L 30 b) (cond (_L 31 b) 1696485474 1651035661) (cond (_L 29 b) 1605099745 1558667214)) (cond (_L 26 b) (cond (_L 27 b) 1511727214 1464268529) (cond (_L 25 b) 1416279569 1367748349))) (cond (_L 20 b) (cond (_L 22 b) (cond (_L 23 b) 1318662475 1269009121) (cond (_L 21 b) 1218775013 1167946405)) (cond (_L 18 b) (cond (_L 19 b) 1116509057 1064448210) (cond (_L 17 b) 1011748564 958394247)))) (cond (_L 8 b) (cond (_L 12 b) (cond (_L 14 b) (cond (_L 15 b) 904368789 849655090) (cond (_L 13 b) 794235389 738091227)) (cond (_L 10 b) (cond (_L 11 b) 681203412 623551979) (cond (_L 9 b) 565116149 505874282))) (cond (_L 4 b) (cond (_L 6 b) (cond (_L 7 b) 445803831 384881288) (cond (_L 5 b) 323082132 260380766)) (cond (_L 2 b) (cond (_L 3 b) 196750458 132163267) (cond (_L 1 b) 66589974 0))))))
def jh (b:Nat):Nat:=(cond (_L 32 b) (cond (_L 48 b) (cond (_L 56 b) (cond (_L 60 b) (cond (_L 62 b) (cond (_L 63 b) 2943358315 2909405827) (cond (_L 61 b) 2875182798 2840684883)) (cond (_L 58 b) (cond (_L 59 b) 2805907629 2770846476) (cond (_L 57 b) 2735496751 2699853664))) (cond (_L 52 b) (cond (_L 54 b) (cond (_L 55 b) 2663912305 2627667640) (cond (_L 53 b) 2591114506 2554247607)) (cond (_L 50 b) (cond (_L 51 b) 2517061510 2479550640) (cond (_L 49 b) 2441709273 2403531534)))) (cond (_L 40 b) (cond (_L 44 b) (cond (_L 46 b) (cond (_L 47 b) 2365011389 2326142641) (cond (_L 45 b) 2286918922 2247333689)) (cond (_L 42 b) (cond (_L 43 b) 2207380216 2167051588) (cond (_L 41 b) 2126340692 2085240212))) (cond (_L 36 b) (cond (_L 38 b) (cond (_L 39 b) 2043742620 2001840167) (cond (_L 37 b) 1959524875 1916788529)) (cond (_L 34 b) (cond (_L 35 b) 1873622665 1830018561) (cond (_L 33 b) 1785967228 1741459396))))) (cond (_L 16 b) (cond (_L 24 b) (cond (_L 28 b) (cond (_L 30 b) (cond (_L 31 b) 1696485505 1651035691) (cond (_L 29 b) 1605099774 1558667242)) (cond (_L 26 b) (cond (_L 27 b) 1511727241 1464268555) (cond (_L 25 b) 1416279594 1367748373))) (cond (_L 20 b) (cond (_L 22 b) (cond (_L 23 b) 1318662498 1269009143) (cond (_L 21 b) 1218775034 1167946425)) (cond (_L 18 b) (cond (_L 19 b) 1116509076 1064448228) (cond (_L 17 b) 1011748581 958394263)))) (cond (_L 8 b) (cond (_L 12 b) (cond (_L 14 b) (cond (_L 15 b) 904368804 849655104) (cond (_L 13 b) 794235402 738091239)) (cond (_L 10 b) (cond (_L 11 b) 681203423 623551989) (cond (_L 9 b) 565116158 505874290))) (cond (_L 4 b) (cond (_L 6 b) (cond (_L 7 b) 445803838 384881294) (cond (_L 5 b) 323082137 260380770)) (cond (_L 2 b) (cond (_L 3 b) 196750461 132163269) (cond (_L 1 b) 66589975 0))))))
def ji (s:Nat):Nat:=(cond (_L 16 s) (cond (_L 24 s) (cond (_L 28 s) (cond (_L 30 s) (cond (_L 31 s) (cond (_L 32 s) 4294967296 2147483648) 1073741824) (cond (_L 29 s) 536870912 268435456)) (cond (_L 26 s) (cond (_L 27 s) 134217728 67108864) (cond (_L 25 s) 33554432 16777216))) (cond (_L 20 s) (cond (_L 22 s) (cond (_L 23 s) 8388608 4194304) (cond (_L 21 s) 2097152 1048576)) (cond (_L 18 s) (cond (_L 19 s) 524288 262144) (cond (_L 17 s) 131072 65536)))) (cond (_L 8 s) (cond (_L 12 s) (cond (_L 14 s) (cond (_L 15 s) 32768 16384) (cond (_L 13 s) 8192 4096)) (cond (_L 10 s) (cond (_L 11 s) 2048 1024) (cond (_L 9 s) 512 256))) (cond (_L 4 s) (cond (_L 6 s) (cond (_L 7 s) 128 64) (cond (_L 5 s) 32 16)) (cond (_L 2 s) (cond (_L 3 s) 8 4) (cond (_L 1 s) 2 1)))))
def qy (a b:Nat):Nat:=cond (_L a b) a b
def zd (a b:Nat):Nat:=cond (_L a b) b a
def jk (n:Nat):Nat:=
 let c16:=_L 65536 n
 let n:=cond c16 (_D n 65536) n
 let r:=cond c16 16 0
 let c8:=_L 256 n
 let n:=cond c8 (_D n 256) n
 let r:=cond c8 (J r 8) r
 let c4:=_L 16 n
 let n:=cond c4 (_D n 16) n
 let r:=cond c4 (J r 4) r
 let c2:=_L 4 n
 let n:=cond c2 (_D n 4) n
 let r:=cond c2 (J r 2) r
 cond (_L 2 n) (J r 1) r
def qd (n:Nat):Nat:= cond (Bool.or (_L SC n) (_E n 0)) 0 (let k:=jk n
 let sh:=_S 32 k
 let m:=H n (ji sh)
 let b:=_D (_S m SC) j5
 let base:=J SC (H b j5)
 let uLo:=_D (H (_S m base) SC) base
 let uHi:=J uLo 1
 let u2Hi:=J (_D (H uHi uHi) SC) 1
 let u3Lo:=_D (H (_D (H uLo uLo) SC) uLo) SC
 let u4Hi:=J (_D (H u2Hi u2Hi) SC) 1
 let pos:=J (J (H sh xc) (_D (J u2Hi 1) 2)) (_D (J u4Hi 3) 4)
 let neg:=J (J (jg b) uLo) (_D u3Lo 3)
 _S pos neg)
def qi (n:Nat):Nat:= cond (Bool.or (_L SC n) (_E n 0)) 0 (let k:=jk n
 let sh:=_S 32 k
 let m:=H n (ji sh)
 let b:=_D (_S m SC) j5
 let base:=J SC (H b j5)
 let uLo:=_D (H (_S m base) SC) base
 let uHi:=J uLo 1
 let u2Lo:=_D (H uLo uLo) SC
 let u2Hi:=J (_D (H uHi uHi) SC) 1
 let u3Hi:=J (_D (H u2Hi uHi) SC) 1
 let pos:=J (H sh k5) (_D u2Lo 2)
 let neg:=J (J (jh b) uHi) (_D (J u3Hi 2) 3)
 _S pos neg)
def wu (n:Nat):Nat:= cond (Bool.or (_E n 0) (_L SC n)) 0 (_D (H n (qi n)) SC)
lemma zq {a b:Nat} (h:_L a b=true):a<=b:=Nat.ble_eq.mp h
lemma wh {a b:Nat} (h:_L a b=false):b<a:=by
 by_contra hc;have e:a<=b:=by omega
 have i:_L a b=true:=Nat.ble_eq.mpr e;rw [h] at i;cases i
lemma q7 {a b:Nat} (h:b<a):_L a b=false:=by
 cases e:_L a b
 · rfl
 · exact _ab (zq e) (by omega)
lemma qbf {a b:Nat} (h:a≠b):_E a b=false:=by
 cases e:_E a b
 · rfl
 · exact _ab (Nat.eq_of_beq_eq_true e) h
lemma zu (a b:Nat):qy a b=min a b:=by
 dsimp [qy];cases h:_L a b
 · have:=wh h;simp [cond_false];omega
 · have:=zq h;simp [cond_true];omega
lemma wy (a b:Nat):zd a b=max a b:=by
 dsimp [zd];cases h:_L a b
 · have:=wh h;simp [cond_false];omega
 · have:=zq h;simp [cond_true];omega
lemma wg {f g:G->G} (e:f 0=0) (b:ContinuousOn f (Set.Ici 0)) (a:∀ x ∈ interior (Set.Ici (0:G)),HasDerivAt f (g x) x) (hg:∀ x ∈ interior (Set.Ici (0:G)),0<=g x) : ∀ u:G,0<=u->0<=f u:=by
 have h:MonotoneOn f (Set.Ici 0):= monotoneOn_of_deriv_nonneg (convex_Ici 0) b (fun x hx=>(a x hx).differentiableAt.differentiableWithinAt) (fun x hx=> by rw [(a x hx).deriv];exact hg x hx)
 intro u hu;have i:=h (Set.mem_Ici.mpr le_rfl) hu hu;linarith
lemma qr (k:ℕ) (hk:(k:G)≠0) (x:G) : HasDerivAt (fun t:G=>t ^ k/(k:G)) (x ^ (k-1)) x:=by
 have h:=(hasDerivAt_pow k x).div_const (k:G)
 rwa [mul_div_cancel_left₀ _ hk] at h
lemma qbg {u:G} (hu:0<=u) : log (1+u)<=u-u ^ 2/2+u ^ 3/3:=by
 have h:=wg (f:=fun x=>x-x ^ 2/2+x ^ 3/3-log (1+x)) (g:=fun x=>x ^ 3/(1+x)) (by simp) (by
   refine ContinuousOn.sub ?_ (Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id) ?_)
   · fun_prop
   · intro x hx;simp only [Set.mem_Ici] at hx;simp only [Set.mem_compl_iff,Set.mem_singleton_iff];linarith)
  (fun x hx=> by
   rw [interior_Ici] at hx;simp only [Set.mem_Ioi] at hx;have j:1+x≠0:=by linarith
   have b:HasDerivAt (fun t:G=>t-t ^ 2/2+t ^ 3/3) (1-x+x ^ 2) x:=by
     have k:=hasDerivAt_id' x;have q:=qr 2 (by norm_num) x
     have r:=qr 3 (by norm_num) x
     simpa [Pi.sub_def,Pi.add_def] using (k.sub q).add r
   have e:HasDerivAt (fun t:G=>log (1+t)) (1/(1+x)) x:=by
     simpa using ((hasDerivAt_const x (1:G)).add (hasDerivAt_id x)).log j
   have a:=b.sub e;have i:1-x+x ^ 2-1/(1+x)=x ^ 3/(1+x):=by field_simp [j];ring
   rwa [i] at a)
  (fun x hx=> by rw [interior_Ici] at hx;simp only [Set.mem_Ioi] at hx;positivity)
  u hu
 linarith
lemma qbh {u:G} (hu:0<=u) : u-u ^ 2/2+u ^ 3/3-u ^ 4/4<=log (1+u):=by
 have h:=wg (f:=fun x=>log (1+x)-(x-x ^ 2/2+x ^ 3/3-x ^ 4/4)) (g:=fun x=>x ^ 4/(1+x)) (by simp) (by
   refine ContinuousOn.sub (Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id) ?_) ?_
   · intro x hx;simp only [Set.mem_Ici] at hx;simp only [Set.mem_compl_iff,Set.mem_singleton_iff];linarith
   · fun_prop)
  (fun x hx=> by
   rw [interior_Ici] at hx;simp only [Set.mem_Ioi] at hx;have j:1+x≠0:=by linarith
   have b:HasDerivAt (fun t:G=>log (1+t)) (1/(1+x)) x:=by
     simpa using ((hasDerivAt_const x (1:G)).add (hasDerivAt_id x)).log j
   have e:HasDerivAt (fun t:G=>t-t ^ 2/2+t ^ 3/3-t ^ 4/4) (1-x+x ^ 2-x ^ 3) x:=by
     have k:=hasDerivAt_id' x;have q:=qr 2 (by norm_num) x
     have r:=qr 3 (by norm_num) x
     have v:=qr 4 (by norm_num) x
     simpa [Pi.sub_def,Pi.add_def] using ((k.sub q).add r).sub v
   have a:=b.sub e;have i:1/(1+x)-(1-x+x ^ 2-x ^ 3)=x ^ 4/(1+x):=by field_simp [j];ring
   rwa [i] at a)
  (fun x hx=> by rw [interior_Ici] at hx;simp only [Set.mem_Ioi] at hx;positivity)
  u hu
 linarith
lemma qbi {u:G} (hu:0<=u) : log (1+u)<=u-u ^ 2/2+u ^ 3/3-u ^ 4/4+u ^ 5/5-u ^ 6/6+u ^ 7/7:=by
 have h:=wg (f:=fun x=>x-x ^ 2/2+x ^ 3/3-x ^ 4/4+x ^ 5/5-x ^ 6/6+x ^ 7/7-log (1+x)) (g:=fun x=>x ^ 7/(1+x)) (by simp) (by
   refine ContinuousOn.sub ?_ (Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id) ?_)
   · fun_prop
   · intro x hx;simp only [Set.mem_Ici] at hx;simp only [Set.mem_compl_iff,Set.mem_singleton_iff];linarith)
  (fun x hx=> by
   rw [interior_Ici] at hx;simp only [Set.mem_Ioi] at hx;have j:1+x≠0:=by linarith
   have b:HasDerivAt (fun t:G=>t-t ^ 2/2+t ^ 3/3-t ^ 4/4+t ^ 5/5-t ^ 6/6+t ^ 7/7) (1-x+x ^ 2-x ^ 3+x ^ 4-x ^ 5+x ^ 6) x:=by
     have k:=hasDerivAt_id' x;have q:=qr 2 (by norm_num) x
     have r:=qr 3 (by norm_num) x
     have v:=qr 4 (by norm_num) x
     have y:=qr 5 (by norm_num) x
     have z:=qr 6 (by norm_num) x
     have p7:=qr 7 (by norm_num) x
     simpa [Pi.sub_def,Pi.add_def] using (((((k.sub q).add r).sub v).add y).sub z).add p7
   have e:HasDerivAt (fun t:G=>log (1+t)) (1/(1+x)) x:=by
     simpa using ((hasDerivAt_const x (1:G)).add (hasDerivAt_id x)).log j
   have a:=b.sub e;have i:1-x+x ^ 2-x ^ 3+x ^ 4-x ^ 5+x ^ 6-1/(1+x)=x ^ 7/(1+x):=by field_simp [j];ring
   rwa [i] at a)
  (fun x hx=> by rw [interior_Ici] at hx;simp only [Set.mem_Ioi] at hx;positivity)
  u hu
 linarith
lemma qbj {u:G} (hu:0<=u) : u-u ^ 2/2+u ^ 3/3-u ^ 4/4+u ^ 5/5-u ^ 6/6+u ^ 7/7-u ^ 8/8<=log (1+u):=by
 have h:=wg (f:=fun x=>log (1+x)-(x-x ^ 2/2+x ^ 3/3-x ^ 4/4+x ^ 5/5-x ^ 6/6+x ^ 7/7-x ^ 8/8)) (g:=fun x=>x ^ 8/(1+x)) (by simp) (by
   refine ContinuousOn.sub (Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id) ?_) ?_
   · intro x hx;simp only [Set.mem_Ici] at hx;simp only [Set.mem_compl_iff,Set.mem_singleton_iff];linarith
   · fun_prop)
  (fun x hx=> by
   rw [interior_Ici] at hx;simp only [Set.mem_Ioi] at hx;have j:1+x≠0:=by linarith
   have b:HasDerivAt (fun t:G=>log (1+t)) (1/(1+x)) x:=by
     simpa using ((hasDerivAt_const x (1:G)).add (hasDerivAt_id x)).log j
   have e:HasDerivAt (fun t:G=>t-t ^ 2/2+t ^ 3/3-t ^ 4/4+t ^ 5/5-t ^ 6/6+t ^ 7/7-t ^ 8/8) (1-x+x ^ 2-x ^ 3+x ^ 4-x ^ 5+x ^ 6-x ^ 7) x:=by
     have k:=hasDerivAt_id' x;have q:=qr 2 (by norm_num) x
     have r:=qr 3 (by norm_num) x
     have v:=qr 4 (by norm_num) x
     have y:=qr 5 (by norm_num) x
     have z:=qr 6 (by norm_num) x
     have p7:=qr 7 (by norm_num) x
     have p8:=qr 8 (by norm_num) x
     simpa [Pi.sub_def,Pi.add_def] using ((((((k.sub q).add r).sub v).add y).sub z).add p7).sub p8
   have a:=b.sub e;have i:1/(1+x)-(1-x+x ^ 2-x ^ 3+x ^ 4-x ^ 5+x ^ 6-x ^ 7)=x ^ 8/(1+x):=by field_simp [j];ring
   rwa [i] at a)
  (fun x hx=> by rw [interior_Ici] at hx;simp only [Set.mem_Ioi] at hx;positivity)
  u hu
 linarith
lemma qcd:(k5:G)/(SC:G)<=log 2/\log 2<=(xc:G)/(SC:G):=by
 have a:=Real.log_two_gt_d9;have b:=Real.log_two_lt_d9
 constructor <;> (dsimp [k5,xc,SC];norm_num at *;linarith)
lemma qcp:∀ b:Fin 63,
 let d:=64+b.1
 jg b.1<=jg (b.1+1)/\
 840*d ^ 8*(jg (b.1+1)-jg b.1) +SC*(420*d ^ 6+210*d ^ 4+140*d ^ 2+105)<=
 SC*(840*d ^ 7+280*d ^ 5+168*d ^ 3+120*d):=by decide
lemma qcq:∀ b:Fin 63,
 let d:=64+b.1
 jh b.1<=jh (b.1+1)/\
 SC*(420*d ^ 6+140*d ^ 4+84*d ^ 2+60)<=
 420*d ^ 7*(jh (b.1+1)-jh b.1) +SC*(210*d ^ 5+105*d ^ 3+70*d):=by decide
lemma qcw (b:Nat) (hb:b<64) : (jg b:G)/(SC:G)<=log ((64+b:G)/64):=by
 induction b with
 | zero=>simp [jg]
 | succ b ih=>
  have j:b<63:=(by omega);have v:=ih (by omega)
  have a:=qcp ⟨b,j⟩;dsimp only at a;have r:(0:G)<(64+b:G):=(by positivity);have e:(0:G)<(SC:G):=by dsimp [SC];positivity
  have h:log ((64+(b+1:Nat):G)/64) = log ((64+b:G)/64)+log (1+1/(64+b:G)):=by
   rw [← _lm (by positivity) (by positivity)]
   congr 1;push_cast;field_simp;ring
  rw [h];have x:=qbj (u:=1/(64+b:G)) (by positivity)
  have k:((840*(64+b) ^ 8*(jg (b+1)-jg b) +SC*(420*(64+b) ^ 6+210*(64+b) ^ 4+140*(64+b) ^ 2+105):Nat):G)<= ((SC*(840*(64+b) ^ 7+280*(64+b) ^ 5+168*(64+b) ^ 3+120*(64+b)):Nat):G):= Nat.cast_le.mpr a.2;push_cast [Nat.cast_sub a.1] at k
  have t:((jg (b+1):G)-(jg b:G))/(SC:G)<= 1/(64+b:G)-(1/(64+b:G)) ^ 2/2+(1/(64+b:G)) ^ 3/3 -(1/(64+b:G)) ^ 4/4+(1/(64+b:G)) ^ 5/5-(1/(64+b:G)) ^ 6/6 +(1/(64+b:G)) ^ 7/7-(1/(64+b:G)) ^ 8/8:=by
   have y:(0:G)<840*(64+b:G) ^ 8*(SC:G):=(by positivity);rw [div_le_iff₀ e]
   have q:((jg (b+1):G)-(jg b:G))*(840*(64+b:G) ^ 8)<= (1/(64+b:G)-(1/(64+b:G)) ^ 2/2+(1/(64+b:G)) ^ 3/3 -(1/(64+b:G)) ^ 4/4+(1/(64+b:G)) ^ 5/5-(1/(64+b:G)) ^ 6/6 +(1/(64+b:G)) ^ 7/7-(1/(64+b:G)) ^ 8/8)*(SC:G)*(840*(64+b:G) ^ 8):=by
    have i:(1/(64+b:G)-(1/(64+b:G)) ^ 2/2+(1/(64+b:G)) ^ 3/3 -(1/(64+b:G)) ^ 4/4+(1/(64+b:G)) ^ 5/5-(1/(64+b:G)) ^ 6/6 +(1/(64+b:G)) ^ 7/7-(1/(64+b:G)) ^ 8/8)*(SC:G)*(840*(64+b:G) ^ 8) = (SC:G)*(840*(64+b:G) ^ 7+280*(64+b:G) ^ 5+168*(64+b:G) ^ 3+120*(64+b:G)) -(SC:G)*(420*(64+b:G) ^ 6+210*(64+b:G) ^ 4+140*(64+b:G) ^ 2+105):=by
     field_simp;ring
    rw [i];linarith
   exact le_of_mul_le_mul_right q (by positivity:(0:G)<840*(64+b:G) ^ 8)
  have:(jg (b+1):G)/(SC:G)=(jg b:G)/(SC:G)+((jg (b+1):G)-(jg b:G))/(SC:G):=(by ring);linarith
lemma qcx (b:Nat) (hb:b<64) : log ((64+b:G)/64)<=(jh b:G)/(SC:G):=by
 induction b with
 | zero=>simp [jh]
 | succ b ih=>
  have j:b<63:=(by omega);have v:=ih (by omega)
  have a:=qcq ⟨b,j⟩;dsimp only at a;have r:(0:G)<(64+b:G):=(by positivity);have e:(0:G)<(SC:G):=by dsimp [SC];positivity
  have h:log ((64+(b+1:Nat):G)/64) = log ((64+b:G)/64)+log (1+1/(64+b:G)):=by
   rw [← _lm (by positivity) (by positivity)]
   congr 1;push_cast;field_simp;ring
  rw [h];have x:=qbi (u:=1/(64+b:G)) (by positivity)
  have k:((SC*(420*(64+b) ^ 6+140*(64+b) ^ 4+84*(64+b) ^ 2+60):Nat):G)<= ((420*(64+b) ^ 7*(jh (b+1)-jh b) +SC*(210*(64+b) ^ 5+105*(64+b) ^ 3+70*(64+b)):Nat):G):= Nat.cast_le.mpr a.2;push_cast [Nat.cast_sub a.1] at k
  have t:1/(64+b:G)-(1/(64+b:G)) ^ 2/2+(1/(64+b:G)) ^ 3/3 -(1/(64+b:G)) ^ 4/4+(1/(64+b:G)) ^ 5/5-(1/(64+b:G)) ^ 6/6 +(1/(64+b:G)) ^ 7/7<=((jh (b+1):G)-(jh b:G))/(SC:G):=by
   rw [le_div_iff₀ e]
   have q:(1/(64+b:G)-(1/(64+b:G)) ^ 2/2+(1/(64+b:G)) ^ 3/3 -(1/(64+b:G)) ^ 4/4+(1/(64+b:G)) ^ 5/5-(1/(64+b:G)) ^ 6/6 +(1/(64+b:G)) ^ 7/7)*(SC:G)*(420*(64+b:G) ^ 7)<= ((jh (b+1):G)-(jh b:G))*(420*(64+b:G) ^ 7):=by
    have i:(1/(64+b:G)-(1/(64+b:G)) ^ 2/2+(1/(64+b:G)) ^ 3/3 -(1/(64+b:G)) ^ 4/4+(1/(64+b:G)) ^ 5/5-(1/(64+b:G)) ^ 6/6 +(1/(64+b:G)) ^ 7/7)*(SC:G)*(420*(64+b:G) ^ 7) = (SC:G)*(420*(64+b:G) ^ 6+140*(64+b:G) ^ 4+84*(64+b:G) ^ 2+60) -(SC:G)*(210*(64+b:G) ^ 5+105*(64+b:G) ^ 3+70*(64+b:G)):=by
     field_simp;ring
    rw [i];linarith
   exact le_of_mul_le_mul_right q (by positivity:(0:G)<420*(64+b:G) ^ 7)
  have:(jh (b+1):G)/(SC:G)=(jh b:G)/(SC:G)+((jh (b+1):G)-(jh b:G))/(SC:G):=(by ring);linarith
lemma qdd:∀ s:Fin 33,ji s.1=2 ^ s.1:=by decide
lemma qdr (s:Nat) (hs:s<=32):ji s=2 ^ s:= qdd ⟨s,by omega⟩
lemma vw {n d w:Nat} (hd:d=2 ^ w) (h1:1<=n) (h2:n<d*d) :
   let c:=_L d n
   let n':=cond c (n/d) n
   let r':=cond c w 0
   1<=n' /\ n' < d/\2 ^ r' * n' <= n/\n<2 ^ r' * (n' + 1):=by
 intro c n' r'
 have a:0<d:=by rw [hd];positivity
 cases i:_L d n
 · have j:n<d:=wh i;have h:c=false:=i;simp only [n',r',h,cond_false,pow_zero,_om];exact ⟨h1,j,le_rfl,by omega⟩
 · have k:d<=n:=zq i;have h:c=true:=i;simp only [n',r',h,cond_true,← hd];have q:=Nat.div_add_mod n d;have t:=Nat.mod_lt n a;have b:1<=n/d:=Nat.div_pos k a;have e:n/d<d:=(Nat.div_lt_iff_lt_mul a).mpr h2
   refine ⟨b,e,?_,?_⟩
   · rw [mul_comm];exact Nat.div_mul_le_self n d
   · nlinarith
lemma qcy (n:Nat) (h1:1<=n) (h2:n<SC) : jk n<32/\2 ^ jk n<=n/\n<2 ^ (jk n+1):=by
 dsimp [SC] at h2
 have u1:jk n =
    let j:=_L 65536 n
    let t:=cond j (n/65536) n
    let i:=cond j 16 0
    let k:=_L 256 t
    let q:=cond k (t/256) t
    let r2:=cond k (i+8) i
    let v:=_L 16 q
    let r:=cond v (q/16) q
    let r3:=cond v (r2+4) r2
    let c2:=_L 4 r
    let n4:=cond c2 (r/4) r
    let r4:=cond c2 (r3+2) r3
    cond (_L 2 n4) (r4+1) r4:=rfl
 rw [u1]
 let j:=_L 65536 n
 let t:=cond j (n/65536) n
 let i:=cond j 16 0
 obtain ⟨k1,u2,g3,g4⟩:=vw (n:=n) (d:=65536) (w:=16) (by norm_num) h1 (by omega)
 let k:=_L 256 t
 let q:=cond k (t/256) t
 let a:=cond k 8 0
 obtain ⟨k2,u3,g5,y⟩:=vw (n:=t) (d:=256) (w:=8) (by norm_num) k1 (by omega)
 let v:=_L 16 q
 let r:=cond v (q/16) q
 let b:=cond v 4 0
 obtain ⟨k3,u4,g6,z⟩:=vw (n:=q) (d:=16) (w:=4) (by norm_num) k2 (by omega)
 let c2:=_L 4 r
 let n4:=cond c2 (r/4) r
 let e:=cond c2 2 0
 obtain ⟨u0,u5,g7,h5⟩:=vw (n:=r) (d:=4) (w:=2) (by norm_num) k3 (by omega)
 let c1:=_L 2 n4
 let n5:=cond c1 (n4/2) n4
 let h:=cond c1 1 0
 obtain ⟨u7,u6,h6,h7⟩:=vw (n:=n4) (d:=2) (w:=1) (by norm_num) u0 (by omega)
 have x:n5=1:=(by dsimp only [n5,c1] at *;omega);have h9:cond k (i+8) i=i+a:=(by dsimp only [a];cases k <;> simp);have g0:cond v (i+a+4) (i+a)=i+a+b:=(by dsimp only [b];cases v <;> simp);have g1:cond c2 (i+a+b+2) (i+a+b)=i+a+b+e:=by dsimp only [e];cases c2 <;> simp
 have g2:cond c1 (i+a+b+e+1) (i+a+b+e)=i+a+b+e+h:=by
   dsimp only [h];cases c1 <;> simp
 have h8:(let j:=_L 65536 n
    let t:=cond j (n/65536) n
    let i:=cond j 16 0
    let k:=_L 256 t
    let q:=cond k (t/256) t
    let r2:=cond k (i+8) i
    let v:=_L 16 q
    let r:=cond v (q/16) q
    let r3:=cond v (r2+4) r2
    let c2:=_L 4 r
    let n4:=cond c2 (r/4) r
    let r4:=cond c2 (r3+2) r3
    cond (_L 2 n4) (r4+1) r4)=i+a+b+e+h:=by
   change cond c1 (cond c2 (cond v (cond k (i+8) i+4) (cond k (i+8) i)+2) (cond v (cond k (i+8) i+4) (cond k (i+8) i))+1) (cond c2 (cond v (cond k (i+8) i+4) (cond k (i+8) i)+2) (cond v (cond k (i+8) i+4) (cond k (i+8) i)))=i+a+b+e+h
   rw [h9,g0,g1,g2]
 rw [h8]
 have g8:i+a+b+e+h<32:=by
   have:i<=16:=(by dsimp only [i];cases j <;> simp);have:a<=8:=(by dsimp only [a];cases k <;> simp);have:b<=4:=(by dsimp only [b];cases v <;> simp);have:e<=2:=(by dsimp only [e];cases c2 <;> simp);have:h<=1:=(by dsimp only [h];cases c1 <;> simp);omega
 refine ⟨g8,?_,?_⟩
 · rw [pow_add,pow_add,pow_add,pow_add]
   have h4:2 ^ h<=n4:=by
    change 2 ^ h*n5<=n4 at h6;simpa [x] using h6
   have h3:2 ^ e*2 ^ h<=r:=_lt (Nat.mul_le_mul_left _ h4) g7;have g9:2 ^ b*(2 ^ e*2 ^ h)<=q:=_lt (Nat.mul_le_mul_left _ h3) g6;have k0:2 ^ a*(2 ^ b*(2 ^ e*2 ^ h))<=t:=_lt (Nat.mul_le_mul_left _ g9) g5;have h0:2 ^ i*(2 ^ a*(2 ^ b*(2 ^ e*2 ^ h)))<=n:=_lt (Nat.mul_le_mul_left _ k0) g3;linarith [show 2 ^ i*2 ^ a*2 ^ b*2 ^ e*2 ^ h=2 ^ i*(2 ^ a*(2 ^ b*(2 ^ e*2 ^ h))) by ring]
 · rw [pow_succ,pow_add,pow_add,pow_add,pow_add]
   have h4:n4+1<=2 ^ h*2:=by
    change n4<2 ^ h*(n5+1) at h7;rw [x] at h7;omega
   have h3:r+1<=2 ^ e*(2 ^ h*2):=by
    change r<2 ^ e*(n4+1) at h5
    have:=Nat.lt_of_lt_of_le h5 (Nat.mul_le_mul_left _ h4);omega
   have g9:q+1<=2 ^ b*(2 ^ e*(2 ^ h*2)):=by
    change q<2 ^ b*(r+1) at z
    have:=Nat.lt_of_lt_of_le z (Nat.mul_le_mul_left _ h3);omega
   have k0:t+1<=2 ^ a*(2 ^ b*(2 ^ e*(2 ^ h*2))):=by
    change t<2 ^ a*(q+1) at y
    have:=Nat.lt_of_lt_of_le y (Nat.mul_le_mul_left _ g9);omega
   have h0:n<2 ^ i*(2 ^ a*(2 ^ b*(2 ^ e*(2 ^ h*2)))):= Nat.lt_of_lt_of_le g4 (Nat.mul_le_mul_left _ k0);linarith [show 2 ^ i*2 ^ a*2 ^ b*2 ^ e*2 ^ h*2 = 2 ^ i*(2 ^ a*(2 ^ b*(2 ^ e*(2 ^ h*2)))) by ring]
lemma q0 (a b:Nat) (hb:0<b):((a/b:Nat):G)<=(a:G)/(b:G):=by
 rw [le_div_iff₀ (Nat.cast_pos.mpr hb)];exact_mod_cast Nat.div_mul_le_self a b
lemma zo (a b:Nat) (hb:0<b):(a:G)/(b:G)<=((a/b+1:Nat):G):=by
 rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
 have:a<(a/b+1)*b:=by
  have e:=Nat.div_add_mod a b;have h:=Nat.mod_lt a hb;nlinarith
 exact_mod_cast _lo this
lemma qq (a b:Nat) (hb:0<b):(a:G)/(b:G)<=(((a+b-1)/b:Nat):G):=by
 rw [div_le_iff₀ (Nat.cast_pos.mpr hb)];have i:=Nat.div_add_mod (a+b-1) b;have j:=Nat.mod_lt (a+b-1) hb;have k:a+b-1+1=a+b:=(by omega);have q:b*((a+b-1)/b)+(a+b-1) % b+1=a+b:=(by omega);have e:a<=b*((a+b-1)/b):=(by omega);have h:a<=((a+b-1)/b)*b:=(by rwa [mul_comm] at e);exact_mod_cast h
lemma zy (a b:Nat):(a:G)-(b:G)<=((a-b:Nat):G):=by
 by_cases h:b<=a
 · rw [Nat.cast_sub h]
 · have e:a-b=0:=Nat.sub_eq_zero_of_le (by omega)
   rw [e];push_cast;have:(a:G)<(b:G):=Nat.cast_lt.mpr (by omega);linarith
lemma qau (n:Nat) (h1:1<=n) (h2:n<SC) :
  let k:=jk n
  let sh:=32-k
  let m:=n*ji sh
  let b:=(m-SC)/j5
  let a:=SC+b*j5
  let u:G:=((m:G)-(a:G))/(a:G)
  sh<=32/\SC<=m/\m<2*SC/\b<64/\a<=m/\0<a/\0<=u/\
  -log ((n:G)/(SC:G)) = (sh:G)*log 2-log ((64+b:G)/64)-log (1+u):=by
 intro k sh m b a u
 obtain ⟨hk,g0,g1⟩:=qcy n h1 h2
 have z:sh<=32:=by omega
 have h8:ji sh=2 ^ sh:=qdr sh z
 have i:m=n*2 ^ sh:=by dsimp [m];rw [h8]
 have q:2 ^ k*2 ^ sh=SC:=by
  rw [← pow_add];have:k+sh=32:=by omega
  rw [this];rfl
 have t:SC<=m:=by
  rw [i,← q];exact Nat.mul_le_mul_right (2 ^ sh) g0
 have v:m<2*SC:=by
  rw [i,← q]
  have h0:n<2*2 ^ k:=by simpa [pow_succ,mul_comm] using g1
  have h3:0<2 ^ sh:=by positivity
  calc n*2 ^ sh<(2*2 ^ k)*2 ^ sh:=Nat.mul_lt_mul_of_pos_right h0 h3
   _ = 2*(2 ^ k*2 ^ sh):=by ring
 have h4:b<64:=by
  dsimp [b,j5,SC] at *;omega
 have h:a<=m:=by
  dsimp [a,b]
  have:=Nat.div_mul_le_self (m-SC) j5
  omega
 have e:0<a:=by dsimp [a,SC];omega
 have x:0<=u:=by
  dsimp [u]
  exact _dn (sub_nonneg.mpr (Nat.cast_le.mpr h)) (Nat.cast_nonneg _)
 refine ⟨z,t,v,h4,h,e,x,?_⟩
 have h5:(0:G)<(SC:G):=by dsimp [SC];positivity
 have h7:(0:G)<(m:G):=Nat.cast_pos.mpr (by omega)
 have r:(0:G)<(a:G):=Nat.cast_pos.mpr e
 have h9:1+u=(m:G)/(a:G):=by
  dsimp [u];field_simp;ring
 have j:(a:G)/(SC:G)=(64+b:G)/64:=by
  dsimp [a,SC,j5];push_cast;ring
 have y:(n:G)/(SC:G)=((64+b:G)/64)*(1+u)/(2:G) ^ sh:=by
  rw [h9,← j]
  have h6:(m:G)=(n:G)*(2:G) ^ sh:=by exact_mod_cast i
  rw [h6];field_simp
 rw [y,_ld (by positivity) (by positivity),_lm (by positivity) (by positivity),Real.log_pow];ring
lemma qce (sh tb i b e a:Nat) (u hL:G) (j:(sh:G)*log 2<=((sh*xc:Nat):G)/(SC:G)) (r:(tb:G)/(SC:G)<=hL) (h2:u-u ^ 2/2+u ^ 3/3-u ^ 4/4<=log (1+u)) (y:(i:G)/(SC:G)<=u) (h3:u ^ 2<=(b:G)/(SC:G)) (h4:(e:G)/(SC:G)<=u ^ 3) (h5:u ^ 4<=(a:G)/(SC:G)) : (sh:G)*log 2-hL-log (1+u)<= (((sh*xc+(b+1)/2+(a+3)/4)-(tb+i+e/3):Nat):G)/(SC:G):=by
 have h:(0:G)<(SC:G):=by dsimp [SC];positivity
 have t:(b:G)/2<=(((b+1)/2:Nat):G):=by
  have:=qq b 2 (by omega);simpa using this
 have v:(a:G)/4<=(((a+3)/4:Nat):G):=by
  have:=qq a 4 (by omega)
  simpa [show a+4-1=a+3 by omega] using this
 have x:((e/3:Nat):G)<=(e:G)/3:=q0 e 3 (by omega)
 have z:u ^ 2/2<=(((b+1)/2:Nat):G)/(SC:G):=by
  have:=_dl t (_lo h);rw [div_right_comm] at this;linarith
 have h0:u ^ 4/4<=(((a+3)/4:Nat):G)/(SC:G):=by
  have:=_dl v (_lo h);rw [div_right_comm] at this;linarith
 have h1:((e/3:Nat):G)/(SC:G)<=u ^ 3/3:=by
  have:=_dl x (_lo h);rw [div_right_comm] at this;linarith
 have k:=_dl (zy (sh*xc+(b+1)/2+(a+3)/4) (tb+i+e/3)) (_lo h);push_cast at k j;have q:(((sh:G)*(xc:G)+(((b+1)/2:Nat):G)+(((a+3)/4:Nat):G)) -((tb:G)+(i:G)+((e/3:Nat):G)))/(SC:G) = ((sh:G)*(xc:G))/(SC:G)+(((b+1)/2:Nat):G)/(SC:G) +(((a+3)/4:Nat):G)/(SC:G)-(tb:G)/(SC:G) -(i:G)/(SC:G)-((e/3:Nat):G)/(SC:G):=(by ring);linarith
lemma qcf (sh tb h b a:Nat) (u hL:G) (q:0<=(sh:G)*log 2-hL-log (1+u)) (j:((sh*k5:Nat):G)/(SC:G)<=(sh:G)*log 2) (r:hL<=(tb:G)/(SC:G)) (h0:log (1+u)<=u-u ^ 2/2+u ^ 3/3) (x:u<=(h:G)/(SC:G)) (h1:(b:G)/(SC:G)<=u ^ 2) (h2:u ^ 3<=(a:G)/(SC:G)) : (((sh*k5+b/2)-(tb+h+(a+2)/3):Nat):G)/(SC:G)<= (sh:G)*log 2-hL-log (1+u):=by
 by_cases hle:sh*k5+b/2<=tb+h+(a+2)/3
 · rw [Nat.sub_eq_zero_of_le hle];simpa using q
 have i:tb+h+(a+2)/3<=sh*k5+b/2:=(by omega);have e:(0:G)<(SC:G):=(by dsimp [SC];positivity);have t:((b/2:Nat):G)<=(b:G)/2:=q0 b 2 (by omega)
 have v:(a:G)/3<=(((a+2)/3:Nat):G):=by
   have:=qq a 3 (by omega)
   simpa [show a+3-1=a+2 by omega] using this
 have y:((b/2:Nat):G)/(SC:G)<=u ^ 2/2:=by
   have:=_dl t (_lo e);rw [div_right_comm] at this;linarith
 have z:u ^ 3/3<=(((a+2)/3:Nat):G)/(SC:G):=by
   have:=_dl v (_lo e);rw [div_right_comm] at this;linarith
 rw [Nat.cast_sub i];push_cast at j ⊢;have k:(((sh:G)*(k5:G)+((b/2:Nat):G)) -((tb:G)+(h:G)+(((a+2)/3:Nat):G)))/(SC:G) = ((sh:G)*(k5:G))/(SC:G)+((b/2:Nat):G)/(SC:G) -(tb:G)/(SC:G)-(h:G)/(SC:G)-(((a+2)/3:Nat):G)/(SC:G):=(by ring);linarith
lemma qa2 (n:Nat) (h1:1<=n) (e:n<SC) : qd n =
   let k:=jk n;let sh:=32-k;let m:=n*ji sh
   let b:=(m-SC)/j5;let base:=SC+b*j5
   let uLo:=((m-base)*SC)/base;let uHi:=uLo+1
   let u2Hi:=(uHi*uHi)/SC+1
   let u3Lo:=((uLo*uLo)/SC*uLo)/SC
   let u4Hi:=(u2Hi*u2Hi)/SC+1
   (sh*xc+(u2Hi+1)/2+(u4Hi+3)/4)-(jg b+uLo+u3Lo/3):=by
 have a:Bool.or (_L SC n) (_E n 0)=false:=by
  rw [q7 e,qbf (by omega)];rfl
 conv_lhs=>unfold qd
 rw [a,cond_false];rfl
lemma qa3 (n:Nat) (h1:1<=n) (e:n<SC) : qi n =
   let k:=jk n;let sh:=32-k;let m:=n*ji sh
   let b:=(m-SC)/j5;let base:=SC+b*j5
   let uLo:=((m-base)*SC)/base;let uHi:=uLo+1
   let u2Lo:=(uLo*uLo)/SC
   let u2Hi:=(uHi*uHi)/SC+1
   let u3Hi:=(u2Hi*uHi)/SC+1
   (sh*k5+u2Lo/2)-(jh b+uHi+(u3Hi+2)/3):=by
 have a:Bool.or (_L SC n) (_E n 0)=false:=by
  rw [q7 e,qbf (by omega)];rfl
 conv_lhs=>unfold qi
 rw [a,cond_false];rfl
lemma zr (n:Nat) (h1:1<=n) (h2:n<=SC) : -log ((n:G)/(SC:G))<=(qd n:G)/(SC:G):=by
 by_cases hEq:n=SC
 · subst hEq;have g7:(SC:G)≠0:=(by dsimp [SC];norm_num);rw [_ds g7,Real.log_one,neg_zero];positivity
 have g3:n<SC:=(by omega);rw [qa2 n h1 g3]
 obtain ⟨u2,k1,k2,g6,x,t,h8,h9⟩:=qau n h1 g3;set k:=jk n;set sh:=32-k;set m:=n*ji sh;set b:=(m-SC)/j5;set e:=SC+b*j5;set u:G:=((m:G)-(e:G))/(e:G);set a:=((m-e)*SC)/e;set r:=a+1;set i:=(r*r)/SC+1;set v:=((a*a)/SC*a)/SC;set h7:=(i*i)/SC+1;have j:(0:G)<(SC:G):=(by dsimp [SC];positivity);have q:0<SC:=by dsimp [SC];omega
 have y:(a:G)/(SC:G)<=u:=by
   rw [div_le_iff₀ j];have h:=q0 ((m-e)*SC) e t;push_cast [Nat.cast_sub x] at h;dsimp [u];linarith [show (((m:G)-(e:G))*(SC:G))/(e:G)=(((m:G)-(e:G))/(e:G))*(SC:G) by ring]
 have z:u<=(r:G)/(SC:G):=by
   rw [le_div_iff₀ j];have h:=zo ((m-e)*SC) e t;push_cast [Nat.cast_sub x] at h;dsimp [u,r];push_cast;linarith [show (((m:G)-(e:G))*(SC:G))/(e:G)=(((m:G)-(e:G))/(e:G))*(SC:G) by ring]
 have h0:u ^ 2<=(i:G)/(SC:G):=by
   have g8:u ^ 2<=((r:G)/(SC:G)) ^ 2:=pow_le_pow_left₀ h8 z 2;have g9:((r:G)/(SC:G)) ^ 2=((r*r:Nat):G)/(SC:G)/(SC:G):=(by push_cast;ring);have g1:=zo (r*r) SC q
   have k0:((r*r:Nat):G)/(SC:G)/(SC:G)<=(i:G)/(SC:G):= _dl g1 (_lo j);linarith
 have h6:(v:G)/(SC:G)<=u ^ 3:=by
   have ha:(((a*a)/SC:Nat):G)<=((a*a:Nat):G)/(SC:G):= q0 (a*a) SC q
   have hb:(v:G)<=((((a*a)/SC:Nat):G)*(a:G))/(SC:G):=by
    have:=q0 (((a*a)/SC)*a) SC q
    simpa [v,Nat.cast_mul] using this
   have hc:(v:G)/(SC:G)<=((a:G)/(SC:G)) ^ 3:=by
    have g4:((((a*a)/SC:Nat):G)*(a:G))/(SC:G)<= (((a*a:Nat):G)/(SC:G)*(a:G))/(SC:G):= _dl (_mr ha (Nat.cast_nonneg _)) (_lo j);have g2:(v:G)<=(((a*a:Nat):G)/(SC:G)*(a:G))/(SC:G):=_lt hb g4;have k3:=_dl g2 (_lo j)
    have u0:(((a*a:Nat):G)/(SC:G)*(a:G))/(SC:G)/(SC:G)=((a:G)/(SC:G)) ^ 3:=by
     push_cast;ring
    linarith
   exact _lt hc (pow_le_pow_left₀ (by positivity) y 3)
 have g0:u ^ 4<=(h7:G)/(SC:G):=by
   have g8:u ^ 4=(u ^ 2) ^ 2:=(by ring);have g9:(u ^ 2) ^ 2<=((i:G)/(SC:G)) ^ 2:=pow_le_pow_left₀ (sq_nonneg u) h0 2
   have g1:=zo (i*i) SC q;have k0:((i*i:Nat):G)/(SC:G)/(SC:G)<=(h7:G)/(SC:G):= _dl g1 (_lo j);have u1:((i:G)/(SC:G)) ^ 2=((i*i:Nat):G)/(SC:G)/(SC:G):=(by push_cast;ring);linarith
 have g5:(sh:G)*log 2<=((sh*xc:Nat):G)/(SC:G):=by
   have h:=_ml qcd.2 (Nat.cast_nonneg sh);push_cast;linarith [show (sh:G)*((xc:G)/(SC:G))=(sh:G)*(xc:G)/(SC:G) by ring]
 rw [h9];exact qce sh (jg b) a i v h7 u (log ((64+b:G)/64)) g5 (qcw b g6) (qbh h8) y h0 h6 g0
lemma x7 (n:Nat) (h1:1<=n) (h2:n<=SC) : (qi n:G)/(SC:G)<=-log ((n:G)/(SC:G)):=by
 by_cases hEq:n=SC
 · subst hEq;have g8:(SC:G)≠0:=by dsimp [SC];norm_num
   have g3:Bool.or (_L SC SC) (_E SC 0)=true:=by
    have:_L SC SC=true:=Nat.ble_eq.mpr le_rfl;rw [this];rfl
   have h0:qi SC=0:=by
    conv_lhs=>unfold qi
    rw [g3,cond_true]
   rw [h0,_ds g8,Real.log_one];simp
 have g4:n<SC:=(by omega);rw [qa3 n h1 g4]
 obtain ⟨u3,k3,u0,g7,x,t,z,y⟩:=qau n h1 g4;set k:=jk n;set sh:=32-k;set m:=n*ji sh;set b:=(m-SC)/j5;set a:=SC+b*j5;set u:G:=((m:G)-(a:G))/(a:G);set v:=((m-a)*SC)/a;set i:=v+1;set h7:=(v*v)/SC;set r:=(i*i)/SC+1;set h8:=(r*i)/SC+1;have e:(0:G)<(SC:G):=(by dsimp [SC];positivity);have q:0<SC:=by dsimp [SC];omega
 have h9:(v:G)/(SC:G)<=u:=by
   rw [div_le_iff₀ e];have h:=q0 ((m-a)*SC) a t;push_cast [Nat.cast_sub x] at h;dsimp [u];linarith [show (((m:G)-(a:G))*(SC:G))/(a:G)=(((m:G)-(a:G))/(a:G))*(SC:G) by ring]
 have j:u<=(i:G)/(SC:G):=by
   rw [le_div_iff₀ e];have h:=zo ((m-a)*SC) a t;push_cast [Nat.cast_sub x] at h;dsimp [u,i];push_cast;linarith [show (((m:G)-(a:G))*(SC:G))/(a:G)=(((m:G)-(a:G))/(a:G))*(SC:G) by ring]
 have h6:(h7:G)/(SC:G)<=u ^ 2:=by
   have ha:=q0 (v*v) SC q
   have hb:(h7:G)/(SC:G)<=((v:G)/(SC:G)) ^ 2:=by
    have:=_dl ha (_lo e);have u1:((v*v:Nat):G)/(SC:G)/(SC:G)=((v:G)/(SC:G)) ^ 2:=(by push_cast;ring);linarith
   exact _lt hb (pow_le_pow_left₀ (by positivity) h9 2)
 have g0:u ^ 2<=(r:G)/(SC:G):=by
   have g9:u ^ 2<=((i:G)/(SC:G)) ^ 2:=pow_le_pow_left₀ z j 2;have k0:((i:G)/(SC:G)) ^ 2=((i*i:Nat):G)/(SC:G)/(SC:G):=(by push_cast;ring);have g5:=zo (i*i) SC q
   have k1:((i*i:Nat):G)/(SC:G)/(SC:G)<=(r:G)/(SC:G):= _dl g5 (_lo e);linarith
 have g1:u ^ 3<=(h8:G)/(SC:G):=by
   have g9:u ^ 3=u ^ 2*u:=(by ring);have k0:u ^ 2*u<=((r:G)/(SC:G))*((i:G)/(SC:G)):= mul_le_mul g0 j z (by positivity)
   have g5:=zo (r*i) SC q;have k1:((r*i:Nat):G)/(SC:G)/(SC:G)<=(h8:G)/(SC:G):= _dl g5 (_lo e)
   have u2:((r:G)/(SC:G))*((i:G)/(SC:G))=((r*i:Nat):G)/(SC:G)/(SC:G):=by
    push_cast;ring
   linarith
 have g6:((sh*k5:Nat):G)/(SC:G)<=(sh:G)*log 2:=by
   have h:=_ml qcd.1 (Nat.cast_nonneg sh);push_cast;linarith [show (sh:G)*((k5:G)/(SC:G))=(sh:G)*(k5:G)/(SC:G) by ring]
 have k2:0<=(sh:G)*log 2-log ((64+b:G)/64)-log (1+u):=by
   rw [← y]
   have g2:(n:G)/(SC:G)<=1:=by
    rw [div_le_one e];exact Nat.cast_le.mpr (_lo g4)
   linarith [Real.log_nonpos (by positivity) g2]
 rw [y];exact qcf sh (jh b) i h7 h8 u (log ((64+b:G)/64)) k2 g6 (qcx b g7) (qbg z) j h6 g1
lemma qal (n:Nat) (hn:n<=SC) : ((n:G)/(SC:G))*log ((n:G)/(SC:G))<=-((wu n:G)/(SC:G)):=by
 by_cases h0:n=0
 · subst h0;simp [wu]
 by_cases hEq:n=SC
 · subst hEq;have i:(SC:G)≠0:=by dsimp [SC];norm_num
   have a:Bool.or (_E SC 0) (_L SC SC)=true:=by
    have:_L SC SC=true:=Nat.ble_eq.mpr le_rfl;rw [this];simp
   have e:wu SC=0:=by
    conv_lhs=>unfold wu
    rw [a,cond_true]
   rw [e,_ds i,Real.log_one];simp
 have r:1<=n:=(by omega);have j:n<SC:=by omega
 have a:Bool.or (_E n 0) (_L SC n)=false:=by
   rw [qbf (by omega),q7 j];rfl
 have e:wu n=(n*qi n)/SC:=by
   conv_lhs=>unfold wu
   rw [a,cond_false];rfl
 rw [e];have h:(0:G)<(SC:G):=(by dsimp [SC];positivity);have b:0<SC:=(by dsimp [SC];omega);have k:=q0 (n*qi n) SC b
 have q:=x7 n r hn;have t:=_ml q (show (0:G)<=(n:G)/(SC:G) by positivity)
 have v:(((n*qi n)/SC:Nat):G)/(SC:G)<=((n:G)/(SC:G))*((qi n:G)/(SC:G)):=by
   have:=_dl k (_lo h);push_cast at this;linarith [show (n:G)*(qi n:G)/(SC:G)/(SC:G)=((n:G)/(SC:G))*((qi n:G)/(SC:G)) by ring]
 linarith
lemma kd (a b:G) {c:G} (hc:0<=c):max a b/c=max (a/c) (b/c):=by
 rcases le_total a b with h | h
 · rw [max_eq_right h,max_eq_right (_dl h hc)]
 · rw [max_eq_left h,max_eq_left (_dl h hc)]
lemma wa (a b:G) {c:G} (hc:0<=c):min a b/c=min (a/c) (b/c):=by
 rcases le_total a b with h | h
 · rw [min_eq_left h,min_eq_left (_dl h hc)]
 · rw [min_eq_right h,min_eq_right (_dl h hc)]
def zi:Nat:=101361
def jw:Nat:=416226461771
def wo:Nat:=2065494201935
noncomputable def x8:G:=-10896555/10000000
noncomputable def j6:G:=-1089725/1000000
noncomputable def k8:G:=236/10000000
def q5:Nat->Nat->Nat
 | 0,_=>100
 | 1,0=>225 | 1,1=>12 | 1,_=>63
 | _,0=>15  | _,1=>165 | _,_=>120
def zz:Nat->Nat->Nat
 | 0,_=>100
 | 1,0=>15  | 1,1=>165 | 1,_=>120
 | _,0=>225 | _,1=>12  | _,_=>63
noncomputable def qh (x y:O):G:=(q5 x.1 y.1:G)/300
noncomputable def qj (x z:O):G:=(zz x.1 z.1:G)/300
noncomputable def kg (x:O) (yz:O×O):G:=qh x yz.1*qj x yz.2
noncomputable def z5 (x:O):G:=if x=0 then 0 else -4597/12500
def kx:Nat->Nat
 | 0=>8589934592
 | _=>7010417420
def zs:Nat->Nat
 | 0=>3871430762
 | 1=>4123114452
 | _=>3380683639
def k9:Nat->Nat
 | 12=>274324908290
 | 15=>274234578339
 | 63=>273470291434
 | 100=>273305072334
 | 120=>273303731464
 | 165=>273465677248
 | _=>273951218140
inductive P2 | mk (a b:Nat)
inductive P3 | mk (a b c:Nat)
inductive P4 | mk (a b c d:Nat)
inductive Box3 | empty | mk (l0 l1 l2 h0 h1 h2:Nat)
inductive Box4 | empty | mk (l0 l1 l2 l3 h0 h1 h2 h3:Nat)
inductive CRes | fail | ok (w rem:Nat) (ws:List Nat)
def wv (a b:Nat):P2:=
 let na:=wu a
 let nb:=wu b
 cond (_L b a) (P2.mk (_S Z1 na) Z1) (let d:=_S b a
  let sOff:=_D (_S (J (H Z1 d) (H na SC)) (H nb SC)) d
  let b0a:=_S (_S (J Z1 (H 32 a)) na) (_D (H sOff a) SC)
  let b0b:=_S (_S (J Z1 (H 32 b)) nb) (_D (H sOff b) SC)
  P2.mk (zd b0a b0b) sOff)
def qs (ci lam hi:Nat):Nat:= cond (_L lam ci) (_D (J (H (_S ci lam) hi) 4294967295) SC) 0
def qt (ci lam li:Nat):Nat:= cond (_L lam ci) 0 (_D (H (_S lam ci) li) SC)
def qcz (c0 c1 c2 l0 l1 l2 h0 h1 h2 lam:Nat):Nat:=
 let pos:=J (J (J lam (qs c0 lam h0)) (qs c1 lam h1)) (qs c2 lam h2)
 let neg:=J (J (qt c0 lam l0) (qt c1 lam l1)) (qt c2 lam l2)
 _S pos neg
def qam (x y:P3):P3×P3:=
 match x,y with
 | P3.mk cx lx hx,P3.mk cy ly hy=>
  cond (_L cy cx) (P3.mk cx lx hx,P3.mk cy ly hy) (P3.mk cy ly hy,P3.mk cx lx hx)
def qeh (c0 c1 c2 l0 l1 l2 h0 h1 h2:Nat):Nat:=
 let (p0,p1):=qam (P3.mk c0 l0 h0) (P3.mk c1 l1 h1)
 let (p1,p2):=qam p1 (P3.mk c2 l2 h2)
 let (p0,p1):=qam p0 p1
 let cap0:=_S SC (J (J l0 l1) l2)
 match p0,p1,p2 with
 | P3.mk a0 la0 ha0,P3.mk a1 la1 ha1,P3.mk a2 _ _=>
  let d0:=_S ha0 la0
  cond (_L cap0 d0) a0 (let cap1:=_S cap0 d0
   let d1:=_S ha1 la1
   cond (_L cap1 d1) a1 a2)
def qbk (c0 c1 c2 l0 l1 l2 h0 h1 h2:Nat):Nat:= qcz c0 c1 c2 l0 l1 l2 h0 h1 h2 (qeh c0 c1 c2 l0 l1 l2 h0 h1 h2)
def qc0 (c0 c1 c2 c3 l0 l1 l2 l3 h0 h1 h2 h3 lam:Nat):Nat:=
 let pos:=J (J (J (J lam (qs c0 lam h0)) (qs c1 lam h1)) (qs c2 lam h2)) (qs c3 lam h3)
 let neg:=J (J (J (qt c0 lam l0) (qt c1 lam l1)) (qt c2 lam l2)) (qt c3 lam l3)
 _S pos neg
def qei (c0 c1 c2 c3 l0 l1 l2 l3 h0 h1 h2 h3:Nat):Nat:=
 let (p0,p1):=qam (P3.mk c0 l0 h0) (P3.mk c1 l1 h1)
 let (p2,p3):=qam (P3.mk c2 l2 h2) (P3.mk c3 l3 h3)
 let (p0,p2):=qam p0 p2
 let (p1,p3):=qam p1 p3
 let (p1,p2):=qam p1 p2
 let cap0:=_S SC (J (J (J l0 l1) l2) l3)
 match p0,p1,p2,p3 with
 | P3.mk a0 la0 ha0,P3.mk a1 la1 ha1,P3.mk a2 la2 ha2,P3.mk a3 _ _=>
  let d0:=_S ha0 la0
  cond (_L cap0 d0) a0 (let cap1:=_S cap0 d0
   let d1:=_S ha1 la1
   cond (_L cap1 d1) a1 (let cap2:=_S cap1 d1
    let d2:=_S ha2 la2
    cond (_L cap2 d2) a2 a3))
def jx (c0 c1 c2 c3 l0 l1 l2 l3 h0 h1 h2 h3:Nat):Nat:= qc0 c0 c1 c2 c3 l0 l1 l2 l3 h0 h1 h2 h3 (qei c0 c1 c2 c3 l0 l1 l2 l3 h0 h1 h2 h3)
def kp (l0 l1 l2 h0 h1 h2:Nat):Box3:=
 let sl:=J (J l0 l1) l2
 let sh:=J (J h0 h1) h2
 cond (Bool.or (Bool.or (Bool.or (Bool.or (_L 4294967297 sl) (_L (J sh 1) SC)) (_L (J h0 1) l0)) (_L (J h1 1) l1)) (_L (J h2 1) l2)) Box3.empty (let h0:=qy h0 (_S SC (_S sl l0));let l0:=zd l0 (_S SC (_S sh h0))
  let h1:=qy h1 (_S SC (_S sl l1));let l1:=zd l1 (_S SC (_S sh h1))
  let h2:=qy h2 (_S SC (_S sl l2));let l2:=zd l2 (_S SC (_S sh h2))
  cond (Bool.or (Bool.or (_L (J h0 1) l0) (_L (J h1 1) l1)) (_L (J h2 1) l2)) Box3.empty (Box3.mk l0 l1 l2 h0 h1 h2))
def xt (l0 l1 l2 h0 h1 h2:Nat):Box3:=
 match kp l0 l1 l2 h0 h1 h2 with
 | Box3.empty=>Box3.empty
 | Box3.mk l0 l1 l2 h0 h1 h2=>
  match kp l0 l1 l2 h0 h1 h2 with
  | Box3.empty=>Box3.empty
  | Box3.mk l0 l1 l2 h0 h1 h2=>
   cond (Bool.or (_L 4294967297 (J (J l0 l1) l2)) (_L (J (J (J h0 h1) h2) 1) SC)) Box3.empty (Box3.mk l0 l1 l2 h0 h1 h2)
def kq (sym12:Bool) (l0 l1 l2 l3 h0 h1 h2 h3:Nat):Box4:=
 let sl:=J (J (J l0 l1) l2) l3
 let sh:=J (J (J h0 h1) h2) h3
 cond (Bool.or (Bool.or (Bool.or (Bool.or (Bool.or (_L 4294967297 sl) (_L (J sh 1) SC)) (_L (J h0 1) l0)) (_L (J h1 1) l1)) (_L (J h2 1) l2)) (_L (J h3 1) l3)) Box4.empty (let h0:=qy h0 (_S SC (_S sl l0));let l0:=zd l0 (_S SC (_S sh h0))
  let h1:=qy h1 (_S SC (_S sl l1));let l1:=zd l1 (_S SC (_S sh h1))
  let h2:=qy h2 (_S SC (_S sl l2));let l2:=zd l2 (_S SC (_S sh h2))
  let h3:=qy h3 (_S SC (_S sl l3));let l3:=zd l3 (_S SC (_S sh h3))
  cond (Bool.or (Bool.or (Bool.or (_L (J (J h0 h1) 1) zi) (_L (J (J h2 h3) 1) zi)) (_L (J (J h0 h2) 1) zi)) (_L (J (J h1 h3) 1) zi)) Box4.empty (let l0:=zd l0 (zd (_S zi h1) (_S zi h2))
   let l1:=zd l1 (zd (_S zi h0) (_S zi h3))
   let l2:=zd l2 (zd (_S zi h3) (_S zi h0))
   let l3:=zd l3 (zd (_S zi h2) (_S zi h1))
   let h2:=cond sym12 (qy h2 h1) h2
   let l1:=cond sym12 (zd l1 l2) l1
   cond (Bool.or (Bool.or (Bool.or (_L (J h0 1) l0) (_L (J h1 1) l1)) (_L (J h2 1) l2)) (_L (J h3 1) l3)) Box4.empty (Box4.mk l0 l1 l2 l3 h0 h1 h2 h3)))
def w7 (sym12:Bool) (l0 l1 l2 l3 h0 h1 h2 h3:Nat):Box4:=
 match kq sym12 l0 l1 l2 l3 h0 h1 h2 h3 with
 | Box4.empty=>Box4.empty
 | Box4.mk l0 l1 l2 l3 h0 h1 h2 h3=>
  match kq sym12 l0 l1 l2 l3 h0 h1 h2 h3 with
  | Box4.empty=>Box4.empty
  | Box4.mk l0 l1 l2 l3 h0 h1 h2 h3=>
   cond (Bool.or (_L 4294967297 (J (J (J l0 l1) l2) l3)) (_L (J (J (J (J h0 h1) h2) h3) 1) SC)) Box4.empty (Box4.mk l0 l1 l2 l3 h0 h1 h2 h3)
def qb6 (l0 l1 l2 h0 h1 h2:Nat):P3:=
 let c0:=_D (J l0 h0) 2
 let c1:=_D (J l1 h1) 2
 let c2:=_D (J l2 h2) 2
 let s:=J (J c0 c1) c2
 cond (_L s SC) (let d:=_S SC s
   let a0:=qy (_S h0 c0) d;let d:=_S d a0
   let a1:=qy (_S h1 c1) d;let d:=_S d a1
   let a2:=qy (_S h2 c2) d
   P3.mk (J c0 a0) (J c1 a1) (J c2 a2))
  (let d:=_S s SC
   let s0:=qy (_S c0 l0) d;let d:=_S d s0
   let s1:=qy (_S c1 l1) d;let d:=_S d s1
   let s2:=qy (_S c2 l2) d
   P3.mk (_S c0 s0) (_S c1 s1) (_S c2 s2))
def qb7 (l0 l1 l2 l3 h0 h1 h2 h3:Nat):P4:=
 let c0:=_D (J l0 h0) 2
 let c1:=_D (J l1 h1) 2
 let c2:=_D (J l2 h2) 2
 let c3:=_D (J l3 h3) 2
 let s:=J (J (J c0 c1) c2) c3
 cond (_L s SC) (let d:=_S SC s
   let a0:=qy (_S h0 c0) d;let d:=_S d a0
   let a1:=qy (_S h1 c1) d;let d:=_S d a1
   let a2:=qy (_S h2 c2) d;let d:=_S d a2
   let a3:=qy (_S h3 c3) d
   P4.mk (J c0 a0) (J c1 a1) (J c2 a2) (J c3 a3))
  (let d:=_S s SC
   let s0:=qy (_S c0 l0) d;let d:=_S d s0
   let s1:=qy (_S c1 l1) d;let d:=_S d s1
   let s2:=qy (_S c2 l2) d;let d:=_S d s2
   let s3:=qy (_S c3 l3) d
   P4.mk (_S c0 s0) (_S c1 s1) (_S c2 s2) (_S c3 s3))
def x9 (c0 c1 c2 y ol0 ol1 ol2:Nat):P3:=
 let k0:=q5 0 y;let k1:=q5 1 y;let k2:=q5 2 y
 let cyLo:=zd 1 (_D (J (J (H c0 k0) (H c1 k1)) (H c2 k2)) 300)
 let nlHi:=qd cyLo
 P3.mk (J ol0 (_D (J (H nlHi k0) 599) 600)) (J ol1 (_D (J (H nlHi k1) 599) 600)) (J ol2 (_D (J (H nlHi k2) 599) 600))
def va (l0 l1 l2 h0 h1 h2 z oi ol0 ol1 ol2:Nat):P4:=
 let k0:=zz 0 z;let k1:=zz 1 z;let k2:=zz 2 z
 let tl:=_D (J (J (H l0 k0) (H l1 k1)) (H l2 k2)) 300
 let th:=qy SC (_D (J (J (J (H h0 k0) (H h1 k1)) (H h2 k2)) 299) 300)
 match wv tl th with
 | P2.mk b0o so=>
  P4.mk (J oi (_D (J b0o 1) 2)) (J ol0 (_D (J (J (H so k0) (H (_S 300 k0) Z1)) 599) 600)) (J ol1 (_D (J (J (H so k1) (H (_S 300 k1) Z1)) 599) 600)) (J ol2 (_D (J (J (H so k2) (H (_S 300 k2) Z1)) 599) 600))
def xu (l0 l1 l2 h0 h1 h2:Nat):Nat:=
 match qb6 l0 l1 l2 h0 h1 h2 with
 | P3.mk c0 c1 c2=>
 match x9 c0 c1 c2 0 (zs 0) (zs 1) (zs 2) with
 | P3.mk ol0 ol1 ol2=>
 match x9 c0 c1 c2 1 ol0 ol1 ol2 with
 | P3.mk ol0 ol1 ol2=>
 match x9 c0 c1 c2 2 ol0 ol1 ol2 with
 | P3.mk ol0 ol1 ol2=>
 match va l0 l1 l2 h0 h1 h2 0 0 ol0 ol1 ol2 with
 | P4.mk oi ol0 ol1 ol2=>
 match va l0 l1 l2 h0 h1 h2 1 oi ol0 ol1 ol2 with
 | P4.mk oi ol0 ol1 ol2=>
 match va l0 l1 l2 h0 h1 h2 2 oi ol0 ol1 ol2 with
 | P4.mk oi ol0 ol1 ol2=>
 J oi (qbk ol0 ol1 ol2 l0 l1 l2 h0 h1 h2)
def qaa (ka kb la ha lb hb sLo sHi:Nat):P2:=
 let numLo:=
  cond (_L kb ka) (let ymax:=qy hb (_S sLo la)
    J (H ka (_S sLo ymax)) (H kb ymax))
   (let xmax:=qy ha (_S sLo lb)
    J (H kb (_S sLo xmax)) (H ka xmax))
 let numHi:=
  cond (_L kb ka) (let xmax:=qy ha (_S sHi lb)
    J (H ka xmax) (H kb (_S sHi xmax)))
   (let ymax:=qy hb (_S sHi la)
    J (H kb ymax) (H ka (_S sHi ymax)))
 let tl:=zd (_D numLo 300) (_D (H zi (qy ka kb)) 300)
 let th:=qy SC (zd tl (_D (J numHi 299) 300))
 wv tl th
def kl (kFn:Nat->Nat->Nat) (xa xb rLo rHi k ga gb:Nat):P2:=
 let ka:=kFn xa k;let kb:=kFn xb k
 cond (_E ka kb) (let v:=k9 ka
   P2.mk (J ga v) (J gb v))
  (let n1:=J (H rLo ka) (H (_S SC rLo) kb)
   let n2:=J (H rHi ka) (H (_S SC rHi) kb)
   let vmin:=qy (_D n1 300) (_D n2 300)
   let vmax:=qy SC (zd (_D (J n1 299) 300) (_D (J n2 299) 300))
   match wv vmin vmax with
   | P2.mk b0o so=>
    P2.mk (J (J ga b0o) (_D (J (J (H so ka) (H (_S 300 ka) Z1)) 299) 300)) (J (J gb b0o) (_D (J (J (H so kb) (H (_S 300 kb) Z1)) 299) 300)))
def wb (kFn:Nat->Nat->Nat) (xa xb rLo rHi:Nat):P2:=
 match kl kFn xa xb rLo rHi 0 0 0 with
 | P2.mk ga gb=>
  match kl kFn xa xb rLo rHi 1 ga gb with
  | P2.mk ga gb=>kl kFn xa xb rLo rHi 2 ga gb
def xh (xNat:Nat):Nat:=
 let y:=_D (H xNat SC) k5
 let q:=_D y SC
 cond (_L 31 q) 4294967295 (let f:=_S y (H q SC)
  let t:=_D (H f k5) SC
  let t2:=_D (H t t) SC
  let t3:=_D (H t2 t) SC
  let t4:=_D (H t2 t2) SC
  let eNegF:=_S (_S (J (J SC (_D t2 2)) (_D t4 24)) t) (_D t3 6)
  let eNegX:=_D eNegF (ji q)
  let rt:=_D (H SC SC) (J SC eNegX)
  zd 1 (qy 4294967295 rt))
def q3 (pos neg:Nat):Nat:= cond (_L neg pos) (let d:=_S pos neg
  cond (_L 85899345920 d) 4294967295 (xh d))
 (let d:=_S neg pos
  cond (_L 85899345920 d) 1 (zd 1 (qy 4294967295 (_S SC (xh d)))))
def ke (kFn:Nat->Nat->Nat) (o0 o1 o2 o3 c0 c1 c2 c3 y b0 b1 b2 b3:Nat):P4:=
 let k0:=kFn o0 y;let k1:=kFn o1 y;let k2:=kFn o2 y;let k3:=kFn o3 y
 let cyLo:=zd 1 (_D (J (J (J (H c0 k0) (H c1 k1)) (H c2 k2)) (H c3 k3)) 300)
 let nlHi:=qd cyLo
 P4.mk (J b0 (_D (J (H nlHi k0) 599) 600)) (J b1 (_D (J (H nlHi k1) 599) 600)) (J b2 (_D (J (H nlHi k2) 599) 600)) (J b3 (_D (J (H nlHi k3) 599) 600))
def ja (kFn:Nat->Nat->Nat) (oa ob la ha lb hb sLo sHi y oi ola olb:Nat):P3:=
 let ka:=kFn oa y;let kb:=kFn ob y
 match qaa ka kb la ha lb hb sLo sHi with
 | P2.mk s0 sl=>
  P3.mk (J oi s0) (J ola (_D (J (J (H sl ka) (H (_S 300 ka) Z1)) 299) 300)) (J olb (_D (J (J (H sl kb) (H (_S 300 kb) Z1)) 299) 300))
def zx (kFn:Nat->Nat->Nat) (oa ob la ha lb hb sLo sHi oi ola olb:Nat):P3:=
 match ja kFn oa ob la ha lb hb sLo sHi 0 oi ola olb with
 | P3.mk oi ola olb=>
  match ja kFn oa ob la ha lb hb sLo sHi 1 oi ola olb with
  | P3.mk oi ola olb=>ja kFn oa ob la ha lb hb sLo sHi 2 oi ola olb
def wx (o0 o1 o2 o3 l0 l1 l2 l3 h0 h1 h2 h3:Nat) (side:Bool):Nat:=
 match qb7 l0 l1 l2 l3 h0 h1 h2 h3 with
 | P4.mk c0 c1 c2 c3=>
 match ke q5 o0 o1 o2 o3 c0 c1 c2 c3 0 (kx o0) (kx o1) (kx o2) (kx o3) with
 | P4.mk b0 b1 b2 b3=>
 match ke q5 o0 o1 o2 o3 c0 c1 c2 c3 1 b0 b1 b2 b3 with
 | P4.mk b0 b1 b2 b3=>
 match ke q5 o0 o1 o2 o3 c0 c1 c2 c3 2 b0 b1 b2 b3 with
 | P4.mk b0 b1 b2 b3=>
 match ke zz o0 o1 o2 o3 c0 c1 c2 c3 0 b0 b1 b2 b3 with
 | P4.mk b0 b1 b2 b3=>
 match ke zz o0 o1 o2 o3 c0 c1 c2 c3 1 b0 b1 b2 b3 with
 | P4.mk b0 b1 b2 b3=>
 match ke zz o0 o1 o2 o3 c0 c1 c2 c3 2 b0 b1 b2 b3 with
 | P4.mk b0 b1 b2 b3=>
 let rLoOf (la hb:Nat):Nat:=let d:=J la hb;cond (_E d 0) 0 (_D (H la SC) d)
 let rHiOf (ha lb:Nat):Nat:=let d:=J ha lb;cond (_E d 0) SC (qy SC (_D (_S (J (H ha SC) d) 1) d))
 cond side (let sLo01:=zd (J l0 l1) (_S SC (J h2 h3))
   let sHi01:=qy (J h0 h1) (_S SC (J l2 l3))
   let sLo23:=zd (J l2 l3) (_S SC (J h0 h1))
   let sHi23:=qy (J h2 h3) (_S SC (J l0 l1))
   match zx q5 o0 o1 l0 h0 l1 h1 sLo01 sHi01 0 b0 b1 with
   | P3.mk oi ol0 ol1=>
   match zx q5 o2 o3 l2 h2 l3 h3 sLo23 sHi23 oi b2 b3 with
   | P3.mk oi ol2 ol3=>
   let rLo02:=rLoOf l0 h2;let rHi02:=rHiOf h0 l2
   match wb zz o0 o2 rLo02 rHi02 with
   | P2.mk ga02 gb02=>
   let rt02:=zd 1 (qy 4294967295 (zd rLo02 (qy rHi02 (q3 (J ga02 ol0) (J gb02 ol2)))))
   let rLo13:=rLoOf l1 h3;let rHi13:=rHiOf h1 l3
   match wb zz o1 o3 rLo13 rHi13 with
   | P2.mk ga13 gb13=>
   let rt13:=zd 1 (qy 4294967295 (zd rLo13 (qy rHi13 (q3 (J ga13 ol1) (J gb13 ol3)))))
   J oi (jx (J (J ol0 (qd rt02)) ga02) (J (J ol1 (qd rt13)) ga13) (J (J ol2 (qd (_S SC rt02))) gb02) (J (J ol3 (qd (_S SC rt13))) gb13) l0 l1 l2 l3 h0 h1 h2 h3))
  (let sLo02:=zd (J l0 l2) (_S SC (J h1 h3))
   let sHi02:=qy (J h0 h2) (_S SC (J l1 l3))
   let sLo13:=zd (J l1 l3) (_S SC (J h0 h2))
   let sHi13:=qy (J h1 h3) (_S SC (J l0 l2))
   match zx zz o0 o2 l0 h0 l2 h2 sLo02 sHi02 0 b0 b2 with
   | P3.mk oi ol0 ol2=>
   match zx zz o1 o3 l1 h1 l3 h3 sLo13 sHi13 oi b1 b3 with
   | P3.mk oi ol1 ol3=>
   let rLo01:=rLoOf l0 h1;let rHi01:=rHiOf h0 l1
   match wb q5 o0 o1 rLo01 rHi01 with
   | P2.mk ga01 gb01=>
   let rt01:=zd 1 (qy 4294967295 (zd rLo01 (qy rHi01 (q3 (J ga01 ol0) (J gb01 ol1)))))
   let rLo23:=rLoOf l2 h3;let rHi23:=rHiOf h2 l3
   match wb q5 o2 o3 rLo23 rHi23 with
   | P2.mk ga23 gb23=>
   let rt23:=zd 1 (qy 4294967295 (zd rLo23 (qy rHi23 (q3 (J ga23 ol2) (J gb23 ol3)))))
   J oi (jx (J (J ol0 (qd rt01)) ga01) (J (J ol1 (qd (_S SC rt01))) gb01) (J (J ol2 (qd rt23)) ga23) (J (J ol3 (qd (_S SC rt23))) gb23) l0 l1 l2 l3 h0 h1 h2 h3))
def qx (fuel w rem:Nat) (ws:List Nat) (l0 l1 l2 h0 h1 h2:Nat):CRes:=
 match fuel with
 | 0=>CRes.fail
 | fuel+1=>
  let (tok,w,rem,ws):=
    match rem with
    | 0=> match ws with | []=>(7,0,0,[]) | w0 :: ws0=>(Nat.mod w0 4,_D w0 4,26,ws0)
    | r+1=>(Nat.mod w 4,_D w 4,r,ws)
  cond (_E tok 3) (match xt l0 l1 l2 h0 h1 h2 with
     | Box3.empty=>CRes.ok w rem ws
     | Box3.mk l0 l1 l2 h0 h1 h2=>
      cond (_L (xu l0 l1 l2 h0 h1 h2) jw) (CRes.ok w rem ws) CRes.fail)
  (match xt l0 l1 l2 h0 h1 h2 with
   | Box3.empty=>CRes.fail
   | Box3.mk l0 l1 l2 h0 h1 h2=>
     cond (_E tok 0) (let m:=_D (J l0 h0) 2
       match qx fuel w rem ws l0 l1 l2 m h1 h2 with
       | CRes.fail=>CRes.fail
       | CRes.ok w rem ws=>qx fuel w rem ws m l1 l2 h0 h1 h2)
     (cond (_E tok 1) (let m:=_D (J l1 h1) 2
       match qx fuel w rem ws l0 l1 l2 h0 m h2 with
       | CRes.fail=>CRes.fail
       | CRes.ok w rem ws=>qx fuel w rem ws l0 m l2 h0 h1 h2)
     (cond (_E tok 2) (let m:=_D (J l2 h2) 2
       match qx fuel w rem ws l0 l1 l2 h0 h1 m with
       | CRes.fail=>CRes.fail
       | CRes.ok w rem ws=>qx fuel w rem ws l0 l1 m h0 h1 h2)
      CRes.fail)))
termination_by structural fuel
def qc1:CRes->Bool
 | CRes.ok _ _ _=>true
 | CRes.fail=>false
def jy (ws:List Nat) (l0 l1 l2 h0 h1 h2:Nat):Bool:= qc1 (qx 30 0 0 ws l0 l1 l2 h0 h1 h2)
def q6 (o0 o1 o2 o3:Nat) (sym12:Bool) (fuel w rem:Nat) (ws:List Nat) (l0 l1 l2 l3 h0 h1 h2 h3:Nat):CRes:=
 match fuel with
 | 0=>CRes.fail
 | fuel+1=>
  let (tok,w,rem,ws):=
    match rem with
    | 0=> match ws with | []=>(7,0,0,[]) | w0 :: ws0=>(Nat.mod w0 8,_D w0 8,17,ws0)
    | r+1=>(Nat.mod w 8,_D w 8,r,ws)
  cond (_E tok 4) (match w7 sym12 l0 l1 l2 l3 h0 h1 h2 h3 with
     | Box4.empty=>CRes.ok w rem ws
     | Box4.mk _ _ _ _ _ _ _ _=>CRes.fail)
  (cond (_E tok 5) (match w7 sym12 l0 l1 l2 l3 h0 h1 h2 h3 with
     | Box4.empty=>CRes.ok w rem ws
     | Box4.mk l0 l1 l2 l3 h0 h1 h2 h3=>
      cond (_L (wx o0 o1 o2 o3 l0 l1 l2 l3 h0 h1 h2 h3 false) wo) (CRes.ok w rem ws) CRes.fail)
  (cond (_E tok 6) (match w7 sym12 l0 l1 l2 l3 h0 h1 h2 h3 with
     | Box4.empty=>CRes.ok w rem ws
     | Box4.mk l0 l1 l2 l3 h0 h1 h2 h3=>
      cond (_L (wx o0 o1 o2 o3 l0 l1 l2 l3 h0 h1 h2 h3 true) wo) (CRes.ok w rem ws) CRes.fail)
  (match w7 sym12 l0 l1 l2 l3 h0 h1 h2 h3 with
   | Box4.empty=>CRes.fail
   | Box4.mk l0 l1 l2 l3 h0 h1 h2 h3=>
     cond (_E tok 0) (let m:=_D (J l0 h0) 2
       match q6 o0 o1 o2 o3 sym12 fuel w rem ws l0 l1 l2 l3 m h1 h2 h3 with
       | CRes.fail=>CRes.fail
       | CRes.ok w rem ws=>q6 o0 o1 o2 o3 sym12 fuel w rem ws m l1 l2 l3 h0 h1 h2 h3)
     (cond (_E tok 1) (let m:=_D (J l1 h1) 2
       match q6 o0 o1 o2 o3 sym12 fuel w rem ws l0 l1 l2 l3 h0 m h2 h3 with
       | CRes.fail=>CRes.fail
       | CRes.ok w rem ws=>q6 o0 o1 o2 o3 sym12 fuel w rem ws l0 m l2 l3 h0 h1 h2 h3)
     (cond (_E tok 2) (let m:=_D (J l2 h2) 2
       match q6 o0 o1 o2 o3 sym12 fuel w rem ws l0 l1 l2 l3 h0 h1 m h3 with
       | CRes.fail=>CRes.fail
       | CRes.ok w rem ws=>q6 o0 o1 o2 o3 sym12 fuel w rem ws l0 l1 m l3 h0 h1 h2 h3)
     (cond (_E tok 3) (let m:=_D (J l3 h3) 2
       match q6 o0 o1 o2 o3 sym12 fuel w rem ws l0 l1 l2 l3 h0 h1 h2 m with
       | CRes.fail=>CRes.fail
       | CRes.ok w rem ws=>q6 o0 o1 o2 o3 sym12 fuel w rem ws l0 l1 l2 m h0 h1 h2 h3)
      CRes.fail))))))
termination_by structural fuel
def wi (o0 o1 o2 o3:Nat) (sym12:Bool) (ws:List Nat) (l0 l1 l2 l3 h0 h1 h2 h3:Nat):Bool:= qc1 (q6 o0 o1 o2 o3 sym12 45 0 0 ws l0 l1 l2 l3 h0 h1 h2 h3)
lemma vp {Y:Type*} [FT Y] {q c:Y->G} (hq:qf q) (a:∀ y,0<c y) (b:∑ y,c y<=1) : o q<= ∑ y,q y*(-log (c y)):=by
 have i:0<= ∑ y,(q y*log (q y/c y)-(q y-c y)):= _sn (fun y _=> by
    have h:=wl (hq.1 y) (a y)
    by_cases hy:q y=0
    · simp [hy] at h ⊢;linarith
    · rw [if_neg hy] at h;linarith)
 have j:∑ y,(q y-c y)=1 - ∑ y,c y:=by
  rw [_ssb,hq.2]
 have k:∑ y,q y*log (q y/c y)=-o q + ∑ y,q y*(-log (c y)):=by
  dsimp [o,negMulLog];rw [← _sng,← _sa]
  refine _sr (fun y _=>?_)
  by_cases hqy:q y=0
  · simp [hqy]
  · have e:0<q y:=_lln (hq.1 y) (Ne.symm hqy);rw [_ld (_ng e) (_ng (a y))];ring
 rw [_ssb,j,k] at i;linarith
lemma kf {pa pb rt:G} (y:0<=pa) (z:0<=pb) (t:0<rt) (v:rt<1) : -(pa*log pa+pb*log pb)+(pa+pb)*log (pa+pb)<= pa*(-log rt)+pb*(-log (1-rt)):=by
 by_cases hq:pa+pb=0
 · have j:pa=0:=(by linarith);have k:pb=0:=(by linarith);simp [j,k]
 have a:0<pa+pb:=_lln (by linarith) (Ne.symm hq)
 let q:I->G:=![pa/(pa+pb),pb/(pa+pb)]
 let c:I->G:=![rt,1-rt]
 have b:qf q:=by
   refine ⟨fun i=> by fin_cases i <;> dsimp [q] <;> positivity,?_⟩
   rw [_f2];dsimp [q];field_simp [_ng a]
 have e:∀ i,0<c i:=fun i=> by fin_cases i <;> dsimp [c] <;> linarith
 have h:∑ i,c i<=1:=(by rw [_f2];dsimp [c];linarith);have r:=vp b e h
 have x:=_ml r (_lo a)
 have hL:(pa+pb)*o q=-(pa*log pa+pb*log pb)+(pa+pb)*log (pa+pb):=by
   dsimp [o,negMulLog];rw [_f2];dsimp [q]
   have ha:(pa+pb)*(pa/(pa+pb)*log (pa/(pa+pb)))=pa*log pa-pa*log (pa+pb):=by
    by_cases h0:pa=0
    · simp [h0]
    · rw [_ld h0 (_ng a)];field_simp [_ng a]
   have hb:(pa+pb)*(pb/(pa+pb)*log (pb/(pa+pb)))=pb*log pb-pb*log (pa+pb):=by
    by_cases h0:pb=0
    · simp [h0]
    · rw [_ld h0 (_ng a)];field_simp [_ng a]
   linarith
 have hR:(pa+pb) * ∑ i,q i*(-log (c i))=pa*(-log rt)+pb*(-log (1-rt)):=by
   rw [_f2];dsimp [q,c];field_simp [_ng a]
 linarith
lemma xd (a b:Nat) (g9:a<=b) (hb:b<=SC) : match wv a b with
   | P2.mk k0 so=> ∀ x:G,(a:G)/(SC:G)<=x->x<=(b:G)/(SC:G)-> x*log x<=((k0:G)-(Z1:G))/(SC:G)+(((so:G)-(Z1:G))/(SC:G))*x:=by
 have j:(0:G)<(SC:G):=by dsimp [SC];positivity
 have h0:0<SC:=by dsimp [SC];omega
 by_cases hEq:b<=a
 · have g0:a=b:=(by omega);subst g0
   have r:_L a a=true:=Nat.ble_eq.mpr le_rfl
   have h6:wv a a=P2.mk (Z1-wu a) Z1:=by
    conv_lhs=>unfold wv
    rw [r,cond_true];rfl
   rw [h6];intro x hx1 hx2
   have g3:x=(a:G)/(SC:G):=_la hx2 hx1
   rw [g3]
   have k1:=qal a hb
   have k3:=_dl (zy Z1 (wu a)) (_lo j)
   linarith [show (((Z1-wu a:Nat):G)-(Z1:G))/(SC:G)=((Z1-wu a:Nat):G)/(SC:G)-(Z1:G)/(SC:G) by ring,show ((Z1:G)-(wu a:G))/(SC:G)-(Z1:G)/(SC:G)=-((wu a:G)/(SC:G)) by ring,show (((Z1:G)-(Z1:G))/(SC:G))*((a:G)/(SC:G))=0 by ring]
 have g4:a<b:=by omega
 have r:_L b a=false:=q7 g4
 have h6:wv a b =
    let v:=wu a;let z:=wu b;let d:=b-a
    let e:=(Z1*d+v*SC-z*SC)/d
    let h:=Z1+32*a-v-(e*a)/SC
    let i:=Z1+32*b-z-(e*b)/SC
    P2.mk (max h i) e:=by
   have g5:∀ v z:Nat,cond (_L b a) (P2.mk (_S Z1 v) Z1) (let d:=_S b a
      let e:=_D (_S (J (H Z1 d) (H v SC)) (H z SC)) d
      let h:=_S (_S (J Z1 (H 32 a)) v) (_D (H e a) SC)
      let i:=_S (_S (J Z1 (H 32 b)) z) (_D (H e b) SC)
      P2.mk (zd h i) e) =
     let d:=b-a
     let e:=(Z1*d+v*SC-z*SC)/d
     let h:=Z1+32*a-v-(e*a)/SC
     let i:=Z1+32*b-z-(e*b)/SC
     P2.mk (max h i) e:=fun v z=> by
    rw [r,cond_false];dsimp only;rw [wy];rfl
   exact g5 (wu a) (wu b)
 rw [h6]
 have h4:∀ (v z:Nat),((a:G)/SC)*log ((a:G)/SC)<=-((v:G)/SC)-> ((b:G)/SC)*log ((b:G)/SC)<=-((z:G)/SC)->
    let d:=b-a
    let e:=(Z1*d+v*SC-z*SC)/d
    let h:=Z1+32*a-v-(e*a)/SC
    let i:=Z1+32*b-z-(e*b)/SC
    ∀ x:G,(a:G)/SC<=x->x<=(b:G)/SC-> x*log x<=(((max h i:Nat):G)-Z1)/SC+(((e:G)-Z1)/SC)*x:=by
   intro v z hna hnb d e h i
   have h9:∀ (k nk:Nat),((k:G)/SC)*log ((k:G)/SC)<=-((nk:G)/SC)->
     let h5:=Z1+32*k-nk-(e*k)/SC
     ((k:G)/SC)*log ((k:G)/SC)<= ((h5:G)-Z1)/SC+(((e:G)-Z1)/SC)*((k:G)/SC):=by
    intro k nk k1 h5;have h1:=zy (Z1+32*k) nk;have h2:=zy (Z1+32*k-nk) ((e*k)/SC);have h3:=q0 (e*k) SC h0;have k2:(Z1:G)=32*(SC:G):=by dsimp [Z1,SC];norm_num
    have g1:(Z1:G)+32*(k:G)-(nk:G)-(e:G)*(k:G)/(SC:G)<=(h5:G):=by
     dsimp [h5];push_cast at h1 h2 h3;linarith
    have u0:=_dl g1 (_lo j)
    have g8:(((Z1:G)+32*(k:G)-(nk:G)-(e:G)*(k:G)/(SC:G))-(Z1:G))/(SC:G) +(((e:G)-(Z1:G))/(SC:G))*((k:G)/(SC:G))=-((nk:G)/(SC:G)):=by
     rw [k2];field_simp [_ng j];ring
    linarith [show ((h5:G)-(Z1:G))/(SC:G)=(h5:G)/(SC:G)-(Z1:G)/(SC:G) by ring,show (((Z1:G)+32*(k:G)-(nk:G)-(e:G)*(k:G)/(SC:G))-(Z1:G))/(SC:G) = ((Z1:G)+32*(k:G)-(nk:G)-(e:G)*(k:G)/(SC:G))/(SC:G)-(Z1:G)/(SC:G) by ring]
   have h7:((a:G)/SC)*log ((a:G)/SC)<= (((max h i:Nat):G)-Z1)/SC+(((e:G)-Z1)/SC)*((a:G)/SC):=by
    have h1:=h9 a v hna;have h2:(h:G)<=((max h i:Nat):G):=Nat.cast_le.mpr (le_max_left _ _);have h3:=_dl h2 (_lo j);linarith [show (((max h i:Nat):G)-Z1)/SC=((max h i:Nat):G)/SC-(Z1:G)/SC by ring,show ((h:G)-Z1)/SC=(h:G)/SC-(Z1:G)/SC by ring]
   have h8:((b:G)/SC)*log ((b:G)/SC)<= (((max h i:Nat):G)-Z1)/SC+(((e:G)-Z1)/SC)*((b:G)/SC):=by
    have h1:=h9 b z hnb;have h2:(i:G)<=((max h i:Nat):G):=Nat.cast_le.mpr (le_max_right _ _);have h3:=_dl h2 (_lo j);linarith [show (((max h i:Nat):G)-Z1)/SC=((max h i:Nat):G)/SC-(Z1:G)/SC by ring,show ((i:G)-Z1)/SC=(i:G)/SC-(Z1:G)/SC by ring]
   intro x hx1 hx2
   set xa:G:=(a:G)/SC
   set xb:G:=(b:G)/SC
   have g2:xa<xb:=div_lt_div_of_pos_right (Nat.cast_lt.mpr g4) j
   let t:G:=(x-xa)/(xb-xa)
   have g6:0<=t:=_dn (by linarith) (by linarith)
   have u1:t<=1:=(div_le_one (by linarith)).mpr (by linarith)
   have q:(1-t)*xa+t*xb=x:=by dsimp [t];field_simp [_ng (sub_pos.mpr g2)];ring
   have y:=Real.convexOn_mul_log.2 (Set.mem_Ici.mpr (by positivity:(0:G)<=xa)) (Set.mem_Ici.mpr (by positivity:(0:G)<=xb)) (by linarith:0<=1-t) g6 (by ring:(1-t)+t=1)
   simp only [smul_eq_mul] at y
   rw [q] at y
   have g7:(1-t)*(xa*log xa)+t*(xb*log xb)<= (((max h i:Nat):G)-Z1)/SC+(((e:G)-Z1)/SC)*x:=by
    have h1:=_ml h7 (by linarith:0<=1-t)
    have h2:=_ml h8 g6;have h3:(1-t)*((((max h i:Nat):G)-Z1)/SC+(((e:G)-Z1)/SC)*xa) +t*((((max h i:Nat):G)-Z1)/SC+(((e:G)-Z1)/SC)*xb) = (((max h i:Nat):G)-Z1)/SC+(((e:G)-Z1)/SC)*((1-t)*xa+t*xb):=(by ring);rw [q] at h3;linarith
   exact _lt y g7
 exact h4 (wu a) (wu b) (qal a (_lt g9 hb)) (qal b hb)
lemma qcg (ci lam hi:Nat) (h:_L lam ci=true) : qs ci lam hi=((ci-lam)*hi+4294967295)/SC:=by
 unfold qs;rw [h,cond_true];exact (fun a b c d e:Nat=>(rfl:_D (J (H (_S a b) c) d) e=((a-b)*c+d)/e)) ci lam hi 4294967295 SC
lemma qb0 (ci lam hi:Nat) (h:_L lam ci=false) : qs ci lam hi=0:=by
 unfold qs;rw [h,cond_false]
lemma qch (ci lam li:Nat) (h:_L lam ci=true) : qt ci lam li=0:=by
 unfold qt;rw [h,cond_true]
lemma qb1 (ci lam li:Nat) (h:_L lam ci=false) : qt ci lam li=((lam-ci)*li)/SC:=by
 unfold qt;rw [h,cond_false];exact (fun a b c e:Nat=>(rfl:_D (H (_S a b) c) e=((a-b)*c)/e)) lam ci li SC
lemma wz (ci a li hi:Nat) (p:G) (t:(li:G)/(SC:G)<=p) (v:p<=(hi:G)/(SC:G)) : (((ci:G)-(a:G))/(SC:G))*p<= ((qs ci a hi:G)-(qt ci a li:G))/(SC:G):=by
 have b:(0:G)<(SC:G):=(by dsimp [SC];positivity);have e:0<SC:=by dsimp [SC];omega
 cases h:_L a ci
 · have i:ci<a:=wh h;rw [qb0 ci a hi h,qb1 ci a li h];simp only [Nat.cast_zero,zero_sub]
   have y:(((ci:G)-(a:G))/(SC:G))*p<=(((ci:G)-(a:G))/(SC:G))*((li:G)/(SC:G)):=by
    have j:((ci:G)-(a:G))/(SC:G)<=0:= div_nonpos_of_nonpos_of_nonneg (by have:(ci:G)<(a:G):=Nat.cast_lt.mpr i;linarith) (_lo b)
    exact mul_le_mul_of_nonpos_left t j
   have q:=q0 ((a-ci)*li) SC e;have x:=_dl q (_lo b);rw [Nat.cast_mul,Nat.cast_sub (_lo i)] at x;have r:(((a:G)-(ci:G))*(li:G))/(SC:G)/(SC:G)=-((((ci:G)-(a:G))/(SC:G))*((li:G)/(SC:G))):=(by ring);rw [neg_div];linarith
 · have k:a<=ci:=zq h;rw [qcg ci a hi h,qch ci a li h];simp only [Nat.cast_zero,sub_zero];have y:(((ci:G)-(a:G))/(SC:G))*p<=(((ci:G)-(a:G))/(SC:G))*((hi:G)/(SC:G)):= _ml v (_dn (by have:(a:G)<=(ci:G):=Nat.cast_le.mpr k;linarith) (_lo b))
   have q:=qq ((ci-a)*hi) SC e
   have x:(ci-a)*hi+SC-1=(ci-a)*hi+4294967295:=by
    have z:SC=4294967295+1:=(by norm_num [SC]);omega
   rw [x] at q;have r:=_dl q (_lo b);rw [Nat.cast_mul,Nat.cast_sub k] at r;have h5:(((ci:G)-(a:G))*(hi:G))/(SC:G)/(SC:G)=(((ci:G)-(a:G))/(SC:G))*((hi:G)/(SC:G)):=(by ring);rw [h5] at r
   exact _lt y r
lemma qcr (c0 c1 c2 l0 l1 l2 h0 h1 h2 lam:Nat) (p0 p1 p2:G) (b:p0+p1+p2=1) (i:(l0:G)/SC<=p0) (j:p0<=(h0:G)/SC) (k:(l1:G)/SC<=p1) (q:p1<=(h1:G)/SC) (r:(l2:G)/SC<=p2) (t:p2<=(h2:G)/SC) : ((c0:G)/SC)*p0+((c1:G)/SC)*p1+((c2:G)/SC)*p2<= (qcz c0 c1 c2 l0 l1 l2 h0 h1 h2 lam:G)/SC:=by
 have a:(0:G)<(SC:G):=(by dsimp [SC];positivity);have x:=wz c0 lam l0 h0 p0 i j
 have y:=wz c1 lam l1 h1 p1 k q;have z:=wz c2 lam l2 h2 p2 r t;have e:=_dl (zy (lam+qs c0 lam h0+qs c1 lam h1+qs c2 lam h2) (qt c0 lam l0+qt c1 lam l1+qt c2 lam l2)) (_lo a);push_cast at e
 have v:((c0:G)/SC)*p0+((c1:G)/SC)*p1+((c2:G)/SC)*p2 = (lam:G)/SC+(((c0:G)-lam)/SC)*p0+(((c1:G)-lam)/SC)*p1+(((c2:G)-lam)/SC)*p2:=by
  have:(lam:G)/SC=((lam:G)/SC)*(p0+p1+p2):=(by rw [b,_mo]);linarith [show ((lam:G)/SC)*(p0+p1+p2)=((lam:G)/SC)*p0+((lam:G)/SC)*p1+((lam:G)/SC)*p2 by ring,show (((c0:G)-lam)/SC)*p0=((c0:G)/SC)*p0-((lam:G)/SC)*p0 by ring,show (((c1:G)-lam)/SC)*p1=((c1:G)/SC)*p1-((lam:G)/SC)*p1 by ring,show (((c2:G)-lam)/SC)*p2=((c2:G)/SC)*p2-((lam:G)/SC)*p2 by ring]
 have h:(((lam:G)+(qs c0 lam h0:G)+(qs c1 lam h1:G)+(qs c2 lam h2:G)) -((qt c0 lam l0:G)+(qt c1 lam l1:G)+(qt c2 lam l2:G)))/(SC:G) = (lam:G)/SC+((qs c0 lam h0:G)-(qt c0 lam l0:G))/SC +((qs c1 lam h1:G)-(qt c1 lam l1:G))/SC +((qs c2 lam h2:G)-(qt c2 lam l2:G))/SC:=(by ring);unfold qcz
 change _<=(((lam+qs c0 lam h0+qs c1 lam h1+qs c2 lam h2 -(qt c0 lam l0+qt c1 lam l1+qt c2 lam l2):Nat):G))/SC
 linarith
lemma qb2 (c0 c1 c2 l0 l1 l2 h0 h1 h2:Nat) (p0 p1 p2:G) (hsum:p0+p1+p2=1) (hl0:(l0:G)/SC<=p0) (hh0:p0<=(h0:G)/SC) (hl1:(l1:G)/SC<=p1) (hh1:p1<=(h1:G)/SC) (hl2:(l2:G)/SC<=p2) (hh2:p2<=(h2:G)/SC) : ((c0:G)/SC)*p0+((c1:G)/SC)*p1+((c2:G)/SC)*p2<= (qbk c0 c1 c2 l0 l1 l2 h0 h1 h2:G)/SC:= qcr c0 c1 c2 l0 l1 l2 h0 h1 h2 _ p0 p1 p2 hsum hl0 hh0 hl1 hh1 hl2 hh2
lemma qcs (c0 c1 c2 c3 l0 l1 l2 l3 h0 h1 h2 h3 lam:Nat) (p0 p1 p2 p3:G) (b:p0+p1+p2+p3=1) (i:(l0:G)/SC<=p0) (j:p0<=(h0:G)/SC) (k:(l1:G)/SC<=p1) (q:p1<=(h1:G)/SC) (r:(l2:G)/SC<=p2) (t:p2<=(h2:G)/SC) (v:(l3:G)/SC<=p3) (x:p3<=(h3:G)/SC) : ((c0:G)/SC)*p0+((c1:G)/SC)*p1+((c2:G)/SC)*p2+((c3:G)/SC)*p3<= (qc0 c0 c1 c2 c3 l0 l1 l2 l3 h0 h1 h2 h3 lam:G)/SC:=by
 have a:(0:G)<(SC:G):=(by dsimp [SC];positivity);have z:=wz c0 lam l0 h0 p0 i j
 have t1:=wz c1 lam l1 h1 p1 k q;have t2:=wz c2 lam l2 h2 p2 r t;have t3:=wz c3 lam l3 h3 p3 v x;have e:=_dl (zy (lam+qs c0 lam h0+qs c1 lam h1+qs c2 lam h2+qs c3 lam h3) (qt c0 lam l0+qt c1 lam l1+qt c2 lam l2+qt c3 lam l3)) (_lo a);push_cast at e
 have y:((c0:G)/SC)*p0+((c1:G)/SC)*p1+((c2:G)/SC)*p2+((c3:G)/SC)*p3 = (lam:G)/SC+(((c0:G)-lam)/SC)*p0+(((c1:G)-lam)/SC)*p1 +(((c2:G)-lam)/SC)*p2+(((c3:G)-lam)/SC)*p3:=by
  have:(lam:G)/SC=((lam:G)/SC)*(p0+p1+p2+p3):=(by rw [b,_mo]);linarith [show ((lam:G)/SC)*(p0+p1+p2+p3)=((lam:G)/SC)*p0+((lam:G)/SC)*p1+((lam:G)/SC)*p2+((lam:G)/SC)*p3 by ring,show (((c0:G)-lam)/SC)*p0=((c0:G)/SC)*p0-((lam:G)/SC)*p0 by ring,show (((c1:G)-lam)/SC)*p1=((c1:G)/SC)*p1-((lam:G)/SC)*p1 by ring,show (((c2:G)-lam)/SC)*p2=((c2:G)/SC)*p2-((lam:G)/SC)*p2 by ring,show (((c3:G)-lam)/SC)*p3=((c3:G)/SC)*p3-((lam:G)/SC)*p3 by ring]
 have h:(((lam:G)+(qs c0 lam h0:G)+(qs c1 lam h1:G)+(qs c2 lam h2:G)+(qs c3 lam h3:G)) -((qt c0 lam l0:G)+(qt c1 lam l1:G)+(qt c2 lam l2:G)+(qt c3 lam l3:G)))/(SC:G) = (lam:G)/SC+((qs c0 lam h0:G)-(qt c0 lam l0:G))/SC +((qs c1 lam h1:G)-(qt c1 lam l1:G))/SC +((qs c2 lam h2:G)-(qt c2 lam l2:G))/SC +((qs c3 lam h3:G)-(qt c3 lam l3:G))/SC:=(by ring);unfold qc0
 change _<=(((lam+qs c0 lam h0+qs c1 lam h1+qs c2 lam h2+qs c3 lam h3 -(qt c0 lam l0+qt c1 lam l1+qt c2 lam l2+qt c3 lam l3):Nat):G))/SC
 linarith
lemma qb3 (c0 c1 c2 c3 l0 l1 l2 l3 h0 h1 h2 h3:Nat) (p0 p1 p2 p3:G) (hsum:p0+p1+p2+p3=1) (hl0:(l0:G)/SC<=p0) (hh0:p0<=(h0:G)/SC) (hl1:(l1:G)/SC<=p1) (hh1:p1<=(h1:G)/SC) (hl2:(l2:G)/SC<=p2) (hh2:p2<=(h2:G)/SC) (hl3:(l3:G)/SC<=p3) (hh3:p3<=(h3:G)/SC) : ((c0:G)/SC)*p0+((c1:G)/SC)*p1+((c2:G)/SC)*p2+((c3:G)/SC)*p3<= (jx c0 c1 c2 c3 l0 l1 l2 l3 h0 h1 h2 h3:G)/SC:= qcs c0 c1 c2 c3 l0 l1 l2 l3 h0 h1 h2 h3 _ p0 p1 p2 p3 hsum hl0 hh0 hl1 hh1 hl2 hh2 hl3 hh3
lemma qde (l0 l1 l2 h0 h1 h2:Nat) (y:l0<=h0) (z:l1<=h1) (h3:l2<=h2) (h4:l0+l1+l2<=SC) (h5:SC<=h0+h1+h2) : match qb6 l0 l1 l2 h0 h1 h2 with
   | P3.mk c0 c1 c2=>c0+c1+c2=SC:=by
 have a:qb6 l0 l1 l2 h0 h1 h2 =
    let c0:=(l0+h0)/2;let c1:=(l1+h1)/2;let c2:=(l2+h2)/2
    let s:=c0+c1+c2
    cond (_L s SC) (let d:=SC-s
      let b:=qy (h0-c0) d;let d:=d-b
      let e:=qy (h1-c1) d;let d:=d-e
      let a2:=qy (h2-c2) d
      P3.mk (c0+b) (c1+e) (c2+a2))
     (let d:=s-SC
      let i:=qy (c0-l0) d;let d:=d-i
      let j:=qy (c1-l1) d;let d:=d-j
      let s2:=qy (c2-l2) d
      P3.mk (c0-i) (c1-j) (c2-s2)):=rfl
 rw [a]
 set c0:=(l0+h0)/2;set c1:=(l1+h1)/2;set c2:=(l2+h2)/2
 have k:l0<=c0:=by omega
 have q:c0<=h0:=by omega
 have r:l1<=c1:=by omega
 have t:c1<=h1:=by omega
 have v:l2<=c2:=by omega
 have x:c2<=h2:=by omega
 dsimp only
 cases h:_L (c0+c1+c2) SC
 · have h6:SC<c0+c1+c2:=wh h;simp only [cond_false,zu];omega
 · have h7:c0+c1+c2<=SC:=zq h;simp only [cond_true,zu];omega
lemma qdf (l0 l1 l2 l3 h0 h1 h2 h3:Nat) (h6:l0<=h0) (h7:l1<=h1) (h8:l2<=h2) (h9:l3<=h3) (g0:l0+l1+l2+l3<=SC) (g1:SC<=h0+h1+h2+h3) : match qb7 l0 l1 l2 l3 h0 h1 h2 h3 with
   | P4.mk c0 c1 c2 c3=>c0+c1+c2+c3=SC:=by
 have a:qb7 l0 l1 l2 l3 h0 h1 h2 h3 =
    let c0:=(l0+h0)/2;let c1:=(l1+h1)/2;let c2:=(l2+h2)/2;let c3:=(l3+h3)/2
    let s:=c0+c1+c2+c3
    cond (_L s SC) (let d:=SC-s
      let b:=qy (h0-c0) d;let d:=d-b
      let e:=qy (h1-c1) d;let d:=d-e
      let i:=qy (h2-c2) d;let d:=d-i
      let a3:=qy (h3-c3) d
      P4.mk (c0+b) (c1+e) (c2+i) (c3+a3))
     (let d:=s-SC
      let j:=qy (c0-l0) d;let d:=d-j
      let k:=qy (c1-l1) d;let d:=d-k
      let q:=qy (c2-l2) d;let d:=d-q
      let s3:=qy (c3-l3) d
      P4.mk (c0-j) (c1-k) (c2-q) (c3-s3)):=rfl
 rw [a]
 set c0:=(l0+h0)/2;set c1:=(l1+h1)/2;set c2:=(l2+h2)/2;set c3:=(l3+h3)/2
 have r:l0<=c0:=by omega
 have t:c0<=h0:=by omega
 have v:l1<=c1:=by omega
 have x:c1<=h1:=by omega
 have y:l2<=c2:=by omega
 have z:c2<=h2:=by omega
 have h4:l3<=c3:=by omega
 have h5:c3<=h3:=by omega
 dsimp only
 cases h:_L (c0+c1+c2+c3) SC
 · have g2:SC<c0+c1+c2+c3:=wh h;simp only [cond_false,zu];omega
 · have g3:c0+c1+c2+c3<=SC:=zq h;simp only [cond_true,zu];omega
lemma xv (l0 l1 l2 h0 h1 h2:Nat) (p0 p1 p2:G) (u1:p0+p1+p2=1) (g3:(l0:G)/SC<=p0) (g4:p0<=(h0:G)/SC) (g5:(l1:G)/SC<=p1) (g6:p1<=(h1:G)/SC) (g7:(l2:G)/SC<=p2) (g8:p2<=(h2:G)/SC) : match kp l0 l1 l2 h0 h1 h2 with
  | Box3.empty=>False
  | Box3.mk h8 h9 g0 j k q=> h8<=j/\h9<=k/\g0<=q/\ (h8:G)/SC<=p0/\p0<=(j:G)/SC/\ (h9:G)/SC<=p1/\p1<=(k:G)/SC/\ (g0:G)/SC<=p2/\p2<=(q:G)/SC:=by
 have e:(0:G)<(SC:G):=by dsimp [SC];positivity
 have i:∀ a b:Nat,(a:G)/SC<=(b:G)/SC->a<=b:=fun a b h=>
  Nat.cast_le.mp ((div_le_div_iff_of_pos_right e).mp h)
 have u8:l0<=h0:=i l0 h0 (_lt g3 g4)
 have u9:l1<=h1:=i l1 h1 (_lt g5 g6)
 have v0:l2<=h2:=i l2 h2 (_lt g7 g8)
 have v1:l0+l1+l2<=SC:=by
  have:((l0+l1+l2:Nat):G)/SC<=(SC:G)/SC:=by
    push_cast;rw [_ds (_ng e)];linarith [show ((l0:G)+l1+l2)/SC=(l0:G)/SC+(l1:G)/SC+(l2:G)/SC by ring]
  exact i _ _ this
 have v2:SC<=h0+h1+h2:=by
  have:(SC:G)/SC<=((h0+h1+h2:Nat):G)/SC:=by
    push_cast;rw [_ds (_ng e)];linarith [show ((h0:G)+h1+h2)/SC=(h0:G)/SC+(h1:G)/SC+(h2:G)/SC by ring]
  exact i _ _ this
 have u2:kp l0 l1 l2 h0 h1 h2 =
    let sl:=l0+l1+l2;let sh:=h0+h1+h2
    cond (Bool.or (Bool.or (Bool.or (Bool.or (_L 4294967297 sl) (_L (sh+1) SC)) (_L (h0+1) l0)) (_L (h1+1) l1)) (_L (h2+1) l2)) Box3.empty (let h0:=qy h0 (SC-(sl-l0));let l0:=zd l0 (SC-(sh-h0))
       let h1:=qy h1 (SC-(sl-l1));let l1:=zd l1 (SC-(sh-h1))
       let h2:=qy h2 (SC-(sl-l2));let l2:=zd l2 (SC-(sh-h2))
       cond (Bool.or (Bool.or (_L (h0+1) l0) (_L (h1+1) l1)) (_L (h2+1) l2)) Box3.empty (Box3.mk l0 l1 l2 h0 h1 h2)):=rfl
 rw [u2]
 have v3:Bool.or (Bool.or (Bool.or (Bool.or (_L 4294967297 (l0+l1+l2)) (_L (h0+h1+h2+1) SC)) (_L (h0+1) l0)) (_L (h1+1) l1)) (_L (h2+1) l2)=false:=by
  dsimp [SC] at v1 v2 ⊢
  rw [q7 (by omega),q7 (by omega),q7 (by omega),q7 (by omega),q7 (by omega)];rfl
 dsimp only;rw [v3,cond_false];simp only [zu,wy]
 have g1:∀ (a b:Nat) (x:G),(a:G)/SC<=x->(b:G)/SC<=x->((max a b:Nat):G)/SC<=x:= fun a b x ha hb=> by rcases max_cases a b with ⟨h,_⟩ | ⟨h,_⟩ <;> rw [h] <;> assumption
 have g2:∀ (a b:Nat) (x:G),x<=(a:G)/SC->x<=(b:G)/SC->x<=((min a b:Nat):G)/SC:= fun a b x ha hb=> by rcases min_cases a b with ⟨h,_⟩ | ⟨h,_⟩ <;> rw [h] <;> assumption
 have r:∀ (la ha lb hb lc hc:Nat) (pa pb pc:G),pa+pb+pc=1->(la:G)/SC<=pa->pa<=(ha:G)/SC-> (lb:G)/SC<=pb->pb<=(hb:G)/SC->(lc:G)/SC<=pc->pc<=(hc:G)/SC-> lb+lc<=SC->
    let u3:=min ha (SC-(lb+lc))
    let u4:=max la (SC-(hb+hc))
    (u4:G)/SC<=pa/\pa<=(u3:G)/SC:=by
  intro la ha lb hb lc hc pa pb pc hsp hla hha hlb hhb hlc hhc hsl' u3 u4
  constructor
  · apply g1 _ _ _ hla
    by_cases hsub:hb+hc<=SC
    · rw [Nat.cast_sub hsub];push_cast;have:(SC:G)/SC=1:=_ds (_ng e);linarith [show ((SC:G)-((hb:G)+hc))/SC=(SC:G)/SC-(hb:G)/SC-(hc:G)/SC by ring]
    · rw [Nat.sub_eq_zero_of_le (by omega)];push_cast;rw [zero_div]
      exact _lt (by positivity) hla
  · apply g2 _ _ _ hha;rw [Nat.cast_sub hsl'];push_cast;have:(SC:G)/SC=1:=_ds (_ng e);linarith [show ((SC:G)-((lb:G)+lc))/SC=(SC:G)/SC-(lb:G)/SC-(lc:G)/SC by ring]
 have u5:=r l0 h0 l1 h1 l2 h2 p0 p1 p2 u1 g3 g4 g5 g6 g7 g8 (by omega)
 have u6:=r l1 h1 l0 h0 l2 h2 p1 p0 p2 (by linarith) g5 g6 g3 g4 g7 g8 (by omega)
 have u7:=r l2 h2 l0 h0 l1 h1 p2 p0 p1 (by linarith) g7 g8 g3 g4 g5 g6 (by omega)
 set j:=min h0 (SC-(l0+l1+l2-l0));set h8:=max l0 (SC-(h0+h1+h2-j))
 set k:=min h1 (SC-(l0+l1+l2-l1));set h9:=max l1 (SC-(h0+h1+h2-k))
 set q:=min h2 (SC-(l0+l1+l2-l2));set g0:=max l2 (SC-(h0+h1+h2-q))
 have z:p0<=(j:G)/SC:=by
  have:j=min h0 (SC-(l1+l2)):=by dsimp [j];congr 2;omega
  rw [this];exact u5.2
 have h3:p1<=(k:G)/SC:=by
  have:k=min h1 (SC-(l0+l2)):=by dsimp [k];congr 2;omega
  rw [this];exact u6.2
 have h4:p2<=(q:G)/SC:=by
  have:q=min h2 (SC-(l0+l1)):=by dsimp [q];congr 2;omega
  rw [this];exact u7.2
 have h5:(h8:G)/SC<=p0:=by
  have:SC-(h0+h1+h2-j)<=SC-(h1+h2):=by
    have:j<=h0:=min_le_left _ _;omega
  exact _lt (_dl (Nat.cast_le.mpr (max_le_max_left l0 this)) (_lo e)) u5.1
 have h6:(h9:G)/SC<=p1:=by
  have:SC-(h0+h1+h2-k)<=SC-(h0+h2):=by
    have:k<=h1:=min_le_left _ _;omega
  exact _lt (_dl (Nat.cast_le.mpr (max_le_max_left l1 this)) (_lo e)) u6.1
 have h7:(g0:G)/SC<=p2:=by
  have:SC-(h0+h1+h2-q)<=SC-(h0+h1):=by
    have:q<=h2:=min_le_left _ _;omega
  exact _lt (_dl (Nat.cast_le.mpr (max_le_max_left l2 this)) (_lo e)) u7.1
 have g9:h8<=j:=i _ _ (_lt h5 z)
 have k0:h9<=k:=i _ _ (_lt h6 h3)
 have k1:g0<=q:=i _ _ (_lt h7 h4)
 have e0:Bool.or (Bool.or (_L (j+1) h8) (_L (k+1) h9)) (_L (q+1) g0)=false:=by
  rw [q7 (by omega),q7 (by omega),q7 (by omega)];rfl
 rw [e0,cond_false]
 exact ⟨g9,k0,k1,h5,z,h6,h3,h7,h4⟩
lemma qci (l0 l1 l2 h0 h1 h2:Nat) (p0 p1 p2:G) (t:p0+p1+p2=1) (h7:(l0:G)/SC<=p0) (h8:p0<=(h0:G)/SC) (h9:(l1:G)/SC<=p1) (g0:p1<=(h1:G)/SC) (g1:(l2:G)/SC<=p2) (g2:p2<=(h2:G)/SC) : match xt l0 l1 l2 h0 h1 h2 with
  | Box3.empty=>False
  | Box3.mk v y z x j k=> v<=x/\y<=j/\z<=k/\v+y+z<=SC/\SC<=x+j+k/\ (v:G)/SC<=p0/\p0<=(x:G)/SC/\ (y:G)/SC<=p1/\p1<=(j:G)/SC/\ (z:G)/SC<=p2/\p2<=(k:G)/SC:=by
 have e:(0:G)<(SC:G):=by dsimp [SC];positivity
 unfold xt
 have q:=xv l0 l1 l2 h0 h1 h2 p0 p1 p2 t h7 h8 h9 g0 g1 g2
 cases h5:kp l0 l1 l2 h0 h1 h2 with
 | empty=>rw [h5] at q;exact q
 | mk a0 a1 a2 b0 b1 b2=>
  dsimp only;rw [h5] at q
  obtain ⟨_,_,_,g6,g7,g8,g9,k0,k1⟩:=q
  have r:=xv a0 a1 a2 b0 b1 b2 p0 p1 p2 t g6 g7 g8 g9 k0 k1
  cases h6:kp a0 a1 a2 b0 b1 b2 with
  | empty=>dsimp only;rw [h6] at r;exact r
  | mk c0 c1 c2 d0 d1 d2=>
   dsimp only;rw [h6] at r;obtain ⟨h0,h1,h2,k2,k3,u0,u1,u2,u3⟩:=r
   have i:∀ a b:Nat,(a:G)/SC<=(b:G)/SC->a<=b:=fun a b h=>
    Nat.cast_le.mp ((div_le_div_iff_of_pos_right e).mp h)
   have h3:c0+c1+c2<=SC:=by
    have:((c0+c1+c2:Nat):G)/SC<=(SC:G)/SC:=by
     push_cast;rw [_ds (_ng e)];linarith [show ((c0:G)+c1+c2)/SC=(c0:G)/SC+(c1:G)/SC+(c2:G)/SC by ring]
    exact i _ _ this
   have h4:SC<=d0+d1+d2:=by
    have:(SC:G)/SC<=((d0+d1+d2:Nat):G)/SC:=by
     push_cast;rw [_ds (_ng e)];linarith [show ((d0:G)+d1+d2)/SC=(d0:G)/SC+(d1:G)/SC+(d2:G)/SC by ring]
    exact i _ _ this
   have g3:Bool.or (_L 4294967297 (J (J c0 c1) c2)) (_L (J (J (J d0 d1) d2) 1) SC)=false:=by
    have j:_L 4294967297 (c0+c1+c2)=false:=q7 (by dsimp [SC] at h3;omega)
    have k:_L (d0+d1+d2+1) SC=false:=q7 (by dsimp [SC] at h4 ⊢;omega)
    change Bool.or (_L 4294967297 (c0+c1+c2)) (_L (d0+d1+d2+1) SC)=false
    rw [j,k];rfl
   rw [g3,cond_false];exact ⟨h0,h1,h2,h3,h4,k2,k3,u0,u1,u2,u3⟩
lemma xw (y:Bool) (l0 l1 l2 l3 h0 h1 h2 h3:Nat) (p0 p1 p2 p3:G) (e0:p0+p1+p2+p3=1) (g3:(l0:G)/SC<=p0) (g7:p0<=(h0:G)/SC) (g4:(l1:G)/SC<=p1) (g8:p1<=(h1:G)/SC) (g5:(l2:G)/SC<=p2) (g9:p2<=(h2:G)/SC) (g6:(l3:G)/SC<=p3) (k0:p3<=(h3:G)/SC) (e1:(zi:G)/SC<=p0+p1) (e2:(zi:G)/SC<=p2+p3) (e3:(zi:G)/SC<=p0+p2) (e4:(zi:G)/SC<=p1+p3) (k3:y=true->p2<=p1) : match kq y l0 l1 l2 l3 h0 h1 h2 h3 with
  | Box4.empty=>False
  | Box4.mk e5 e7 e9 a1 e6 e8 a0 a2=> e5<=e6/\e7<=e8/\e9<=a0/\a1<=a2/\ (e5:G)/SC<=p0/\p0<=(e6:G)/SC/\ (e7:G)/SC<=p1/\p1<=(e8:G)/SC/\ (e9:G)/SC<=p2/\p2<=(a0:G)/SC/\ (a1:G)/SC<=p3/\p3<=(a2:G)/SC:=by
 have j:(0:G)<(SC:G):=by dsimp [SC];positivity
 have e:∀ a b:Nat,(a:G)/SC<=(b:G)/SC->a<=b:=fun a b h=>
  Nat.cast_le.mp ((div_le_div_iff_of_pos_right j).mp h)
 have b8:l0<=h0:=e _ _ (_lt g3 g7)
 have b9:l1<=h1:=e _ _ (_lt g4 g8)
 have c0:l2<=h2:=e _ _ (_lt g5 g9)
 have c1:l3<=h3:=e _ _ (_lt g6 k0)
 have c2:l0+l1+l2+l3<=SC:=by
  have:((l0+l1+l2+l3:Nat):G)/SC<=(SC:G)/SC:=by
    push_cast;rw [_ds (_ng j)];linarith [show ((l0:G)+l1+l2+l3)/SC=(l0:G)/SC+(l1:G)/SC+(l2:G)/SC+(l3:G)/SC by ring]
  exact e _ _ this
 have c3:SC<=h0+h1+h2+h3:=by
  have:(SC:G)/SC<=((h0+h1+h2+h3:Nat):G)/SC:=by
    push_cast;rw [_ds (_ng j)];linarith [show ((h0:G)+h1+h2+h3)/SC=(h0:G)/SC+(h1:G)/SC+(h2:G)/SC+(h3:G)/SC by ring]
  exact e _ _ this
 have a3:kq y l0 l1 l2 l3 h0 h1 h2 h3 =
    let sl:=l0+l1+l2+l3;let sh:=h0+h1+h2+h3
    cond (Bool.or (Bool.or (Bool.or (Bool.or (Bool.or (_L 4294967297 sl) (_L (sh+1) SC)) (_L (h0+1) l0)) (_L (h1+1) l1)) (_L (h2+1) l2)) (_L (h3+1) l3)) Box4.empty (let h0:=qy h0 (SC-(sl-l0));let l0:=zd l0 (SC-(sh-h0))
       let h1:=qy h1 (SC-(sl-l1));let l1:=zd l1 (SC-(sh-h1))
       let h2:=qy h2 (SC-(sl-l2));let l2:=zd l2 (SC-(sh-h2))
       let h3:=qy h3 (SC-(sl-l3));let l3:=zd l3 (SC-(sh-h3))
       cond (Bool.or (Bool.or (Bool.or (_L (h0+h1+1) zi) (_L (h2+h3+1) zi)) (_L (h0+h2+1) zi)) (_L (h1+h3+1) zi)) Box4.empty (let l0:=zd l0 (zd (zi-h1) (zi-h2))
        let l1:=zd l1 (zd (zi-h0) (zi-h3))
        let l2:=zd l2 (zd (zi-h3) (zi-h0))
        let l3:=zd l3 (zd (zi-h2) (zi-h1))
        let h2:=cond y (qy h2 h1) h2
        let l1:=cond y (zd l1 l2) l1
        cond (Bool.or (Bool.or (Bool.or (_L (h0+1) l0) (_L (h1+1) l1)) (_L (h2+1) l2)) (_L (h3+1) l3)) Box4.empty (Box4.mk l0 l1 l2 l3 h0 h1 h2 h3))):=rfl
 rw [a3]
 have c4:Bool.or (Bool.or (Bool.or (Bool.or (Bool.or (_L 4294967297 (l0+l1+l2+l3)) (_L (h0+h1+h2+h3+1) SC)) (_L (h0+1) l0)) (_L (h1+1) l1)) (_L (h2+1) l2)) (_L (h3+1) l3)=false:=by
  dsimp [SC] at c2 c3 ⊢
  rw [q7 (by omega),q7 (by omega),q7 (by omega),q7 (by omega),q7 (by omega),q7 (by omega)];rfl
 dsimp only;rw [c4,cond_false];simp only [zu,wy]
 have i:∀ (a b:Nat) (x:G),(a:G)/SC<=x->(b:G)/SC<=x->((max a b:Nat):G)/SC<=x:= fun a b x ha hb=> by rcases max_cases a b with ⟨h,_⟩ | ⟨h,_⟩ <;> rw [h] <;> assumption
 have h4:∀ (a b:Nat) (x:G),x<=(a:G)/SC->x<=(b:G)/SC->x<=((min a b:Nat):G)/SC:= fun a b x ha hb=> by rcases min_cases a b with ⟨h,_⟩ | ⟨h,_⟩ <;> rw [h] <;> assumption
 have z:∀ (la ha lb hb lc hc ld hd:Nat) (pa pb pc pd:G),pa+pb+pc+pd=1->(la:G)/SC<=pa->pa<=(ha:G)/SC-> (lb:G)/SC<=pb->pb<=(hb:G)/SC->(lc:G)/SC<=pc->pc<=(hc:G)/SC-> (ld:G)/SC<=pd->pd<=(hd:G)/SC->lb+lc+ld<=SC->
    let a4:=min ha (SC-(lb+lc+ld))
    let a5:=max la (SC-(hb+hc+hd))
    (a5:G)/SC<=pa/\pa<=(a4:G)/SC:=by
  intro la ha lb hb lc hc ld hd pa pb pc pd hsp hla hha hlb hhb hlc hhc hld hhd hsl' a4 a5
  constructor
  · apply i _ _ _ hla
    by_cases hsub:hb+hc+hd<=SC
    · rw [Nat.cast_sub hsub];push_cast;have:(SC:G)/SC=1:=_ds (_ng j);linarith [show ((SC:G)-((hb:G)+hc+hd))/SC=(SC:G)/SC-(hb:G)/SC-(hc:G)/SC-(hd:G)/SC by ring]
    · rw [Nat.sub_eq_zero_of_le (by omega)];push_cast;rw [zero_div]
      exact _lt (by positivity) hla
  · apply h4 _ _ _ hha;rw [Nat.cast_sub hsl'];push_cast;have:(SC:G)/SC=1:=_ds (_ng j);linarith [show ((SC:G)-((lb:G)+lc+ld))/SC=(SC:G)/SC-(lb:G)/SC-(lc:G)/SC-(ld:G)/SC by ring]
 have a6:=z l0 h0 l1 h1 l2 h2 l3 h3 p0 p1 p2 p3 e0 g3 g7 g4 g8 g5 g9 g6 k0 (by omega)
 have a7:=z l1 h1 l0 h0 l2 h2 l3 h3 p1 p0 p2 p3 (by linarith) g4 g8 g3 g7 g5 g9 g6 k0 (by omega)
 have a8:=z l2 h2 l0 h0 l1 h1 l3 h3 p2 p0 p1 p3 (by linarith) g5 g9 g3 g7 g4 g8 g6 k0 (by omega)
 have a9:=z l3 h3 l0 h0 l1 h1 l2 h2 p3 p0 p1 p2 (by linarith) g6 k0 g3 g7 g4 g8 g5 g9 (by omega)
 set r:=min h0 (SC-(l0+l1+l2+l3-l0))
 set b0:=max l0 (SC-(h0+h1+h2+h3-r))
 set q:=min h1 (SC-(l0+l1+l2+l3-l1))
 set b1:=max l1 (SC-(h0+h1+h2+h3-q))
 set t:=min h2 (SC-(l0+l1+l2+l3-l2))
 set b2:=max l2 (SC-(h0+h1+h2+h3-t))
 set v:=min h3 (SC-(l0+l1+l2+l3-l3))
 set b3:=max l3 (SC-(h0+h1+h2+h3-v))
 have h6:p0<=(r:G)/SC:=by
  have:r=min h0 (SC-(l1+l2+l3)):=by dsimp [r];congr 2;omega
  rw [this];exact a6.2
 have h5:p1<=(q:G)/SC:=by
  have:q=min h1 (SC-(l0+l2+l3)):=by dsimp [q];congr 2;omega
  rw [this];exact a7.2
 have h7:p2<=(t:G)/SC:=by
  have:t=min h2 (SC-(l0+l1+l3)):=by dsimp [t];congr 2;omega
  rw [this];exact a8.2
 have h8:p3<=(v:G)/SC:=by
  have:v=min h3 (SC-(l0+l1+l2)):=by dsimp [v];congr 2;omega
  rw [this];exact a9.2
 have b4:(b0:G)/SC<=p0:=by
  have:SC-(h0+h1+h2+h3-r)<=SC-(h1+h2+h3):=by
    have:r<=h0:=min_le_left _ _;omega
  exact _lt (_dl (Nat.cast_le.mpr (max_le_max_left l0 this)) (_lo j)) a6.1
 have b5:(b1:G)/SC<=p1:=by
  have:SC-(h0+h1+h2+h3-q)<=SC-(h0+h2+h3):=by
    have:q<=h1:=min_le_left _ _;omega
  exact _lt (_dl (Nat.cast_le.mpr (max_le_max_left l1 this)) (_lo j)) a7.1
 have b6:(b2:G)/SC<=p2:=by
  have:SC-(h0+h1+h2+h3-t)<=SC-(h0+h1+h3):=by
    have:t<=h2:=min_le_left _ _;omega
  exact _lt (_dl (Nat.cast_le.mpr (max_le_max_left l2 this)) (_lo j)) a8.1
 have b7:(b3:G)/SC<=p3:=by
  have:SC-(h0+h1+h2+h3-v)<=SC-(h0+h1+h2):=by
    have:v<=h3:=min_le_left _ _;omega
  exact _lt (_dl (Nat.cast_le.mpr (max_le_max_left l3 this)) (_lo j)) a9.1
 have c5:zi<=r+q:=e _ _ (by push_cast;linarith [show ((r:G)+q)/SC=(r:G)/SC+(q:G)/SC by ring])
 have c6:zi<=t+v:=e _ _ (by push_cast;linarith [show ((t:G)+v)/SC=(t:G)/SC+(v:G)/SC by ring])
 have c7:zi<=r+t:=e _ _ (by push_cast;linarith [show ((r:G)+t)/SC=(r:G)/SC+(t:G)/SC by ring])
 have c8:zi<=q+v:=e _ _ (by push_cast;linarith [show ((q:G)+v)/SC=(q:G)/SC+(v:G)/SC by ring])
 have c9:Bool.or (Bool.or (Bool.or (_L (r+q+1) zi) (_L (t+v+1) zi)) (_L (r+t+1) zi)) (_L (q+v+1) zi)=false:=by
  rw [q7 (by omega),q7 (by omega),q7 (by omega),q7 (by omega)];rfl
 have k:∀ (pa pb:G) (hb:Nat),(zi:G)/SC<=pa+pb->pb<=(hb:G)/SC->0<=pa-> ((zi-hb:Nat):G)/SC<=pa:=by
  intro pa pb hb hm hpb hpa
  by_cases hle:hb<=zi
  · rw [Nat.cast_sub hle];linarith [show ((zi:G)-hb)/SC=(zi:G)/SC-(hb:G)/SC by ring]
  · rw [Nat.sub_eq_zero_of_le (by omega)];push_cast;rw [zero_div];exact hpa
 have h9:0<=p0:=_lt (by positivity) g3
 have g0:0<=p1:=_lt (by positivity) g4
 have g1:0<=p2:=_lt (by positivity) g5
 have g2:0<=p3:=_lt (by positivity) g6
 set u5:=max b0 (max (zi-q) (zi-t))
 set u6:=max b1 (max (zi-r) (zi-v))
 set k2:=max b2 (max (zi-v) (zi-r))
 set u7:=max b3 (max (zi-t) (zi-q))
 have u0:(u5:G)/SC<=p0:= i _ _ _ b4 (i _ _ _ (k p0 p1 q e1 h5 h9) (k p0 p2 t e3 h7 h9))
 have u1:(u6:G)/SC<=p1:= i _ _ _ b5 (i _ _ _ (k p1 p0 r (by linarith) h6 g0) (k p1 p3 v e4 h8 g0))
 have k1:(k2:G)/SC<=p2:= i _ _ _ b6 (i _ _ _ (k p2 p3 v e2 h8 g1) (k p2 p0 r (by linarith) h6 g1))
 have u2:(u7:G)/SC<=p3:= i _ _ _ b7 (i _ _ _ (k p3 p2 t (by linarith) h7 g2) (k p3 p1 q (by linarith) h5 g2))
 set u8:=cond y (min t q) t
 set u9:=cond y (max u6 k2) u6
 have u3:p2<=(u8:G)/SC:=by
  cases y
  · exact h7
  · exact h4 _ _ _ h7 (_lt (k3 rfl) h5)
 have u4:(u9:G)/SC<=p1:=by
  cases y
  · exact u1
  · exact i _ _ _ u1 (_lt k1 (k3 rfl))
 have v0:u5<=r:=e _ _ (_lt u0 h6)
 have v1:u9<=q:=e _ _ (_lt u4 h5)
 have v2:k2<=u8:=e _ _ (_lt k1 u3)
 have v3:u7<=v:=e _ _ (_lt u2 h8)
 have d0:Bool.or (Bool.or (Bool.or (_L (r+1) u5) (_L (q+1) u9)) (_L (u8+1) k2)) (_L (v+1) u7)=false:=by
  rw [q7 (by omega),q7 (by omega),q7 (by omega),q7 (by omega)];rfl
 rw [c9,cond_false,d0,cond_false]
 exact ⟨v0,v1,v2,v3,u0,h6,u4,h5,k1,u3,u2,h8⟩
lemma qan (e:Bool) (l0 l1 l2 l3 h0 h1 h2 h3:Nat) (p0 p1 p2 p3:G) (v:p0+p1+p2+p3=1) (g6:(l0:G)/SC<=p0) (g7:p0<=(h0:G)/SC) (g8:(l1:G)/SC<=p1) (g9:p1<=(h1:G)/SC) (k0:(l2:G)/SC<=p2) (k1:p2<=(h2:G)/SC) (k2:(l3:G)/SC<=p3) (k3:p3<=(h3:G)/SC) (x:(zi:G)/SC<=p0+p1) (y:(zi:G)/SC<=p2+p3) (z:(zi:G)/SC<=p0+p2) (h4:(zi:G)/SC<=p1+p3) (h5:e=true->p2<=p1) : match w7 e l0 l1 l2 l3 h0 h1 h2 h3 with
  | Box4.empty=>False
  | Box4.mk h6 h8 h9 g0 h7 k q g1=> h6<=h7/\h8<=k/\h9<=q/\g0<=g1/\ h6+h8+h9+g0<=SC/\SC<=h7+k+q+g1/\ (h6:G)/SC<=p0/\p0<=(h7:G)/SC/\ (h8:G)/SC<=p1/\p1<=(k:G)/SC/\ (h9:G)/SC<=p2/\p2<=(q:G)/SC/\ (g0:G)/SC<=p3/\p3<=(g1:G)/SC:=by
 have i:(0:G)<(SC:G):=by dsimp [SC];positivity
 unfold w7
 have r:=xw e l0 l1 l2 l3 h0 h1 h2 h3 p0 p1 p2 p3 v g6 g7 g8 g9 k0 k1 k2 k3 x y z h4 h5
 cases g4:kq e l0 l1 l2 l3 h0 h1 h2 h3 with
 | empty=>rw [g4] at r;exact r
 | mk a0 a1 a2 a3 b0 b1 b2 b3=>
  dsimp only;rw [g4] at r
  obtain ⟨_,_,_,_,u3,u4,u5,u6,u7,u8,u9,v0⟩:=r
  have t:=xw e a0 a1 a2 a3 b0 b1 b2 b3 p0 p1 p2 p3 v u3 u4 u5 u6 u7 u8 u9 v0 x y z h4 h5
  cases g5:kq e a0 a1 a2 a3 b0 b1 b2 b3 with
  | empty=>dsimp only;rw [g5] at t;exact t
  | mk c0 c1 c2 c3 d0 d1 d2 d3=>
   dsimp only;rw [g5] at t;obtain ⟨h0,h1,h2,h3,v1,v2,v3,e0,e1,e2,e3,e4⟩:=t
   have j:∀ a b:Nat,(a:G)/SC<=(b:G)/SC->a<=b:=fun a b h=>
    Nat.cast_le.mp ((div_le_div_iff_of_pos_right i).mp h)
   have g2:c0+c1+c2+c3<=SC:=by
    have:((c0+c1+c2+c3:Nat):G)/SC<=(SC:G)/SC:=by
     push_cast;rw [_ds (_ng i)];linarith [show ((c0:G)+c1+c2+c3)/SC=(c0:G)/SC+(c1:G)/SC+(c2:G)/SC+(c3:G)/SC by ring]
    exact j _ _ this
   have g3:SC<=d0+d1+d2+d3:=by
    have:(SC:G)/SC<=((d0+d1+d2+d3:Nat):G)/SC:=by
     push_cast;rw [_ds (_ng i)];linarith [show ((d0:G)+d1+d2+d3)/SC=(d0:G)/SC+(d1:G)/SC+(d2:G)/SC+(d3:G)/SC by ring]
    exact j _ _ this
   have u0:Bool.or (_L 4294967297 (J (J (J c0 c1) c2) c3)) (_L (J (J (J (J d0 d1) d2) d3) 1) SC)=false:=by
    have k:_L 4294967297 (c0+c1+c2+c3)=false:=q7 (by dsimp [SC] at g2;omega)
    have q:_L (d0+d1+d2+d3+1) SC=false:=q7 (by dsimp [SC] at g3 ⊢;omega)
    change Bool.or (_L 4294967297 (c0+c1+c2+c3)) (_L (d0+d1+d2+d3+1) SC)=false
    rw [k,q];rfl
   rw [u0,cond_false];exact ⟨h0,h1,h2,h3,g2,g3,v1,v2,v3,e0,e1,e2,e3,e4⟩
lemma qa4 (ka kb la ha lb hb t v:Nat) (pa pb:G) (x:(la:G)/SC<=pa) (h7:pa<=(ha:G)/SC) (y:(lb:G)/SC<=pb) (h8:pb<=(hb:G)/SC) (g9:(t:G)/SC<=pa+pb) (k0:pa+pb<=(v:G)/SC) (u4:(zi:G)/SC<=pa+pb) (u5:ka<=300) (u6:kb<=300) (u7:pa+pb<=1) :
  let numLo:=
    cond (_L kb ka) (let ymax:=qy hb (_S t la)
       J (H ka (_S t ymax)) (H kb ymax))
      (let xmax:=qy ha (_S t lb)
       J (H kb (_S t xmax)) (H ka xmax))
  let numHi:=
    cond (_L kb ka) (let xmax:=qy ha (_S v lb)
       J (H ka xmax) (H kb (_S v xmax)))
      (let ymax:=qy hb (_S v la)
       J (H kb ymax) (H ka (_S v ymax)))
  let tl:=zd (_D numLo 300) (_D (H zi (qy ka kb)) 300)
  let th:=qy SC (zd tl (_D (J numHi 299) 300))
  tl<=th/\th<=SC/\
  (tl:G)/SC<=((ka:G)/300)*pa+((kb:G)/300)*pb/\
  ((ka:G)/300)*pa+((kb:G)/300)*pb<=(th:G)/SC:=by
 intro numLo numHi tl th
 have e:(0:G)<(SC:G):=by dsimp [SC];positivity
 have k:∀ a b:Nat,(a:G)/SC<=(b:G)/SC->a<=b:=fun a b h=>
  Nat.cast_le.mp ((div_le_div_iff_of_pos_right e).mp h)
 have z:((ka:G)/300)*pa+((kb:G)/300)*pb<=1:=by
  have u8:0<=pa:=_lt (by positivity) x
  have u9:0<=pb:=_lt (by positivity) y
  have j:(ka:G)/300<=1:=by rw [div_le_one (by norm_num)];exact_mod_cast u5
  have i:(kb:G)/300<=1:=by rw [div_le_one (by norm_num)];exact_mod_cast u6
  nlinarith
 have q:∀ (k1 k2 l1 j l2 i sL:Nat) (q1 q2:G),k2<=k1->(l1:G)/SC<=q1->q1<=(j:G)/SC->(l2:G)/SC<=q2->q2<=(i:G)/SC-> (sL:G)/SC<=q1+q2->
    let ym:=min i (sL-l1)
    ((k1*(sL-ym)+k2*ym:Nat):G)/SC<=(k1:G)*q1+(k2:G)*q2:=by
  intro k1 k2 l1 j l2 i sL q1 q2 hk hl1 _ hl2 hh2 hsL ym
  have k3:(k2:G)<=(k1:G):=Nat.cast_le.mpr hk
  have g5:l1+l2<=j+i:=by
    have:((l1+l2:Nat):G)/SC<=((j+i:Nat):G)/SC:=by
      push_cast;linarith [show ((l1:G)+l2)/SC=(l1:G)/SC+(l2:G)/SC by ring,show ((j:G)+i)/SC=(j:G)/SC+(i:G)/SC by ring]
    exact k _ _ this
  by_cases hcase:i<=sL-l1
  · have g6:ym=i:=min_eq_left hcase;rw [g6]
    by_cases h6:i<=sL
    · push_cast [Nat.cast_sub h6];have g7:(k1:G)*((sL:G)/SC)-((k1:G)-k2)*((i:G)/SC)<=(k1:G)*(q1+q2)-((k1:G)-k2)*q2:=(by nlinarith);linarith [show ((k1:G)*((sL:G)-i)+k2*i)/SC=(k1:G)*((sL:G)/SC)-((k1:G)-k2)*((i:G)/SC) by ring]
    · have v0:sL-i=0:=Nat.sub_eq_zero_of_le (by omega)
      have v1:i=0:=(by omega);subst v1;omega
  · have g6:ym=sL-l1:=min_eq_right (by omega)
    rw [g6]
    by_cases h6:l1<=sL
    · have h5:sL-(sL-l1)=l1:=(by omega);rw [h5];push_cast [Nat.cast_sub h6]
      have g7:((k1:G)-k2)*((l1:G)/SC)+(k2:G)*((sL:G)/SC)<=((k1:G)-k2)*q1+(k2:G)*(q1+q2):=(by nlinarith);linarith [show ((k1:G)*l1+k2*((sL:G)-l1))/SC=((k1:G)-k2)*((l1:G)/SC)+(k2:G)*((sL:G)/SC) by ring]
    · have h0:sL-l1=0:=Nat.sub_eq_zero_of_le (by omega)
      rw [h0,Nat.sub_zero];push_cast;have v2:(sL:G)/SC<=(l1:G)/SC:=_dl (Nat.cast_le.mpr (by omega)) (_lo e)
      have u0:0<=q2:=_lt (by positivity) hl2
      nlinarith [show ((k1:G)*sL+k2*0)/SC=(k1:G)*((sL:G)/SC) by ring]
 have r:∀ (k1 k2 l1 j l2 i sH:Nat) (q1 q2:G),k2<=k1->(l1:G)/SC<=q1->q1<=(j:G)/SC->(l2:G)/SC<=q2->q2<=(i:G)/SC-> q1+q2<=(sH:G)/SC->
    let xm:=min j (sH-l2)
    (k1:G)*q1+(k2:G)*q2<=((k1*xm+k2*(sH-xm):Nat):G)/SC:=by
  intro k1 k2 l1 j l2 i sH q1 q2 hk hl1 hh1 hl2 _ hsH xm
  have k3:(k2:G)<=(k1:G):=Nat.cast_le.mpr hk
  have h9:l2<=sH:=by
    have u1:0<=q1:=_lt (by positivity) hl1
    exact k _ _ (by linarith)
  by_cases hcase:j<=sH-l2
  · have g8:xm=j:=min_eq_left hcase;rw [g8];have h6:j<=sH:=(by omega);push_cast [Nat.cast_sub h6]
    have g7:((k1:G)-k2)*q1+(k2:G)*(q1+q2)<=((k1:G)-k2)*((j:G)/SC)+(k2:G)*((sH:G)/SC):=(by nlinarith);linarith [show ((k1:G)*j+k2*((sH:G)-j))/SC=((k1:G)-k2)*((j:G)/SC)+(k2:G)*((sH:G)/SC) by ring]
  · have g8:xm=sH-l2:=min_eq_right (by omega)
    rw [g8];have h5:sH-(sH-l2)=l2:=(by omega);rw [h5];push_cast [Nat.cast_sub h9]
    have g7:(k1:G)*(q1+q2)-((k1:G)-k2)*q2<=(k1:G)*((sH:G)/SC)-((k1:G)-k2)*((l2:G)/SC):=(by nlinarith);linarith [show ((k1:G)*((sH:G)-l2)+k2*l2)/SC=(k1:G)*((sH:G)/SC)-((k1:G)-k2)*((l2:G)/SC) by ring]
 have u2:(numLo:G)/SC<=(ka:G)*pa+(kb:G)*pb:=by
  dsimp [numLo];cases h:_L kb ka
  · simp only [cond_false,zu];have:=q kb ka lb hb la ha t pb pa (by have:=wh h;omega) y h8 x h7 (by linarith)
    linarith
  · simp only [cond_true,zu];exact q ka kb la ha lb hb t pa pb (zq h) x h7 y h8 g9
 have u3:(ka:G)*pa+(kb:G)*pb<=(numHi:G)/SC:=by
  dsimp [numHi];cases h:_L kb ka
  · simp only [cond_false,zu];have:=r kb ka lb hb la ha v pb pa (by have:=wh h;omega) y h8 x h7 (by linarith)
    linarith
  · simp only [cond_true,zu];exact r ka kb la ha lb hb v pa pb (zq h) x h7 y h8 k0
 have g0:(tl:G)/SC<=((ka:G)/300)*pa+((kb:G)/300)*pb:=by
  dsimp [tl];rw [wy,Nat.cast_max,kd _ _ (_lo e)]
  apply max_le
  · change ((numLo/300:Nat):G)/SC<=_
    have j:=q0 numLo 300 (by omega)
    have i:=_dl j (_lo e);push_cast at i;rw [div_right_comm] at i;linarith
  · change (((zi*qy ka kb)/300:Nat):G)/SC<=_
    have j:=q0 (zi*qy ka kb) 300 (by omega)
    have i:=_dl j (_lo e);rw [zu] at i ⊢;have u8:0<=pa:=_lt (by positivity) x
    have u9:0<=pb:=_lt (by positivity) y
    have h3:(min (ka:G) (kb:G))*(pa+pb)<=(ka:G)*pa+(kb:G)*pb:=by
      have v3:min (ka:G) (kb:G)<=(ka:G):=min_le_left _ _;have e0:min (ka:G) (kb:G)<=(kb:G):=min_le_right _ _;nlinarith
    have h4:(min (ka:G) (kb:G))*((zi:G)/SC)<=(min (ka:G) (kb:G))*(pa+pb):= _ml u4 (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _));push_cast at i;rw [div_right_comm] at i;linarith [show ((zi:G)*(min (ka:G) (kb:G)))/SC/300=((min (ka:G) (kb:G))*((zi:G)/SC))/300 by ring]
 have g1:tl<=SC:=by
  have:(tl:G)/SC<=(SC:G)/SC:=by rw [_ds (_ng e)];linarith
  exact k _ _ this
 have g2:((ka:G)/300)*pa+((kb:G)/300)*pb<=(th:G)/SC:=by
  dsimp [th];rw [zu,wy,Nat.cast_min,wa _ _ (_lo e)]
  apply le_min
  · rw [_ds (_ng e)];exact z
  · rw [Nat.cast_max,kd _ _ (_lo e)];apply le_max_of_le_right
    change _<=(((numHi+299)/300:Nat):G)/SC
    have j:=qq numHi 300 (by omega)
    have i:numHi+300-1=numHi+299:=(by omega);rw [i] at j
    have h3:=_dl j (_lo e);push_cast at h3;rw [div_right_comm] at h3;linarith
 have g3:tl<=th:=by
  dsimp [th];rw [zu,wy];exact le_min g1 (le_max_left _ _)
 have g4:th<=SC:=by dsimp [th];rw [zu];exact min_le_left _ _
 exact ⟨g3,g4,g0,g2⟩
lemma qa5:∀ k ∈ ({12,15,63,100,120,165,225}:Finset Nat), k9 k=2*Z1-(k*qi ((k*SC+299)/300))/300:=by
 intro k hk
 fin_cases hk <;> exact Nat.eq_of_beq_eq_true (rfl:_E _ _ = true)
lemma qae (k:Nat) (hk:k ∈ ({12,15,63,100,120,165,225}:Finset Nat)) : ((k:G)/300)*log ((k:G)/300)<=((k9 k:G)-2*(Z1:G))/(SC:G):=by
 have x:0<k:=(by fin_cases hk <;> omega);have y:k<=225:=(by fin_cases hk <;> omega);have a:(0:G)<(SC:G):=(by dsimp [SC];positivity);set b:=(k*SC+299)/300
 have q:1<=b:=(by dsimp [b,SC];omega);have i:b<=SC:=by dsimp [b,SC];omega
 have e:(k:G)/300<=(b:G)/SC:=by
  have h1:=qq (k*SC) 300 (by omega)
  have h2:k*SC+300-1=k*SC+299:=(by omega);rw [h2] at h1
  have h3:=_dl h1 (_lo a);push_cast at h3;have h0:(k:G)*(SC:G)/300/SC=(k:G)/300:=(by field_simp [_ng a]);dsimp [b];linarith
 have r:log ((k:G)/300)<=log ((b:G)/SC):= _ll (by positivity) e
 have h4:=x7 b q i
 have t:((k:G)/300)*log ((k:G)/300)<=-(((k:G)*(qi b:G))/300/SC):=by
  have:=_ml (show log ((k:G)/300)<=-((qi b:G)/SC) by linarith) (show (0:G)<=(k:G)/300 by positivity)
  linarith [show ((k:G)/300) * -((qi b:G)/SC)=-(((k:G)*(qi b:G))/300/SC) by ring]
 have v:=q0 (k*qi b) 300 (by omega)
 have h:=_dl v (_lo a);push_cast at h;have z:=qa5 k hk;rw [z];have j:=_dl (zy (2*Z1) ((k*qi b)/300)) (_lo a);push_cast at j;dsimp [b] at j h t;linarith [show ((2*(Z1:G)-(((k*qi ((k*SC+299)/300))/300:Nat):G))/SC)-2*(Z1:G)/SC = -((((k*qi ((k*SC+299)/300))/300:Nat):G)/SC) by ring,show ((((2*Z1-(k*qi ((k*SC+299)/300))/300:Nat):G)-2*(Z1:G))/SC) = ((2*Z1-(k*qi ((k*SC+299)/300))/300:Nat):G)/SC-2*(Z1:G)/SC by ring]
lemma qb8 (x y:O):q5 x.1 y.1 ∈ ({12,15,63,100,120,165,225}:Finset Nat):=by
 fin_cases x <;> fin_cases y <;> decide
lemma qdv (x y:O):zz x.1 y.1 ∈ ({12,15,63,100,120,165,225}:Finset Nat):=by
 fin_cases x <;> fin_cases y <;> decide
lemma w4 (x:O):q5 x.1 0+q5 x.1 1+q5 x.1 2=300:=by
 fin_cases x <;> decide
lemma xl (x:O):zz x.1 0+zz x.1 1+zz x.1 2=300:=by
 fin_cases x <;> decide
lemma xx (x y:O):12<=q5 x.1 y.1:=by fin_cases x <;> fin_cases y <;> decide
lemma qa6 (x y:O):12<=zz x.1 y.1:=by fin_cases x <;> fin_cases y <;> decide
lemma xy (x:O):z5 x<=((kx x.1:G)-(Z0:G))/(SC:G):=by
 fin_cases x <;> dsimp [z5,kx,Z0,SC] <;> norm_num
lemma qc2:∀ x:O, zs x.1=kx x.1 - ((q5 x.1 0*qi ((q5 x.1 0*SC+299)/300))/300 + (q5 x.1 1*qi ((q5 x.1 1*SC+299)/300))/300 + (q5 x.1 2*qi ((q5 x.1 2*SC+299)/300))/300):=by
 intro x;fin_cases x <;> exact Nat.eq_of_beq_eq_true (rfl:_E _ _ = true)
lemma xe (x:O) : z5 x-o (qh x)<=((zs x.1:G)-(Z0:G))/(SC:G):=by
 have b:(0:G)<(SC:G):=by dsimp [SC];positivity
 have h:-o (qh x)=∑ y:O,qh x y*log (qh x y):=by
  simp only [o,negMulLog,neg_mul,_sng,neg_neg]
 rw [show z5 x-o (qh x)=z5 x+(-o (qh x)) by ring,h,_f3]
 dsimp [qh]
 have a:∀ y:O,((q5 x.1 y.1:G)/300)*log ((q5 x.1 y.1:G)/300)<= -((((q5 x.1 y.1*qi ((q5 x.1 y.1*SC+299)/300))/300:Nat):G)/SC):=by
  intro y;have e:=qae (q5 x.1 y.1) (qb8 x y);have j:=qa5 (q5 x.1 y.1) (qb8 x y);rw [j] at e
  have k:(q5 x.1 y.1*qi ((q5 x.1 y.1*SC+299)/300))/300<=2*Z1:=by
   fin_cases x <;> fin_cases y <;> exact zq (rfl:_L _ _ = true)
  rw [Nat.cast_sub k] at e;push_cast at e;linarith [show ((2*(Z1:G)-(((q5 x.1 y.1*qi ((q5 x.1 y.1*SC+299)/300))/300:Nat):G))-2*(Z1:G))/SC = -((((q5 x.1 y.1*qi ((q5 x.1 y.1*SC+299)/300))/300:Nat):G)/SC) by ring]
 have r:=a 0;have t:=a 1;have v:=a 2;dsimp only [Fin.val_zero,Fin.val_one,Fin.val_two] at r t v;have z:=xy x;rw [qc2 x];have i:=_dl (zy (kx x.1) ((q5 x.1 0*qi ((q5 x.1 0*SC+299)/300))/300 +(q5 x.1 1*qi ((q5 x.1 1*SC+299)/300))/300 +(q5 x.1 2*qi ((q5 x.1 2*SC+299)/300))/300)) (_lo b);push_cast at i
 have q:(((kx x.1:G)-((((q5 x.1 0*qi ((q5 x.1 0*SC+299)/300))/300:Nat):G) +(((q5 x.1 1*qi ((q5 x.1 1*SC+299)/300))/300:Nat):G) +(((q5 x.1 2*qi ((q5 x.1 2*SC+299)/300))/300:Nat):G)))-(Z0:G))/SC<= (((kx x.1-((q5 x.1 0*qi ((q5 x.1 0*SC+299)/300))/300 +(q5 x.1 1*qi ((q5 x.1 1*SC+299)/300))/300 +(q5 x.1 2*qi ((q5 x.1 2*SC+299)/300))/300):Nat):G)-(Z0:G))/SC:=by
  linarith [show (((kx x.1:G)-((((q5 x.1 0*qi ((q5 x.1 0*SC+299)/300))/300:Nat):G) +(((q5 x.1 1*qi ((q5 x.1 1*SC+299)/300))/300:Nat):G) +(((q5 x.1 2*qi ((q5 x.1 2*SC+299)/300))/300:Nat):G)))-(Z0:G))/SC = ((kx x.1:G)-((((q5 x.1 0*qi ((q5 x.1 0*SC+299)/300))/300:Nat):G) +(((q5 x.1 1*qi ((q5 x.1 1*SC+299)/300))/300:Nat):G) +(((q5 x.1 2*qi ((q5 x.1 2*SC+299)/300))/300:Nat):G)))/SC-(Z0:G)/SC by ring,show (((kx x.1-((q5 x.1 0*qi ((q5 x.1 0*SC+299)/300))/300 +(q5 x.1 1*qi ((q5 x.1 1*SC+299)/300))/300 +(q5 x.1 2*qi ((q5 x.1 2*SC+299)/300))/300):Nat):G)-(Z0:G))/SC = ((kx x.1-((q5 x.1 0*qi ((q5 x.1 0*SC+299)/300))/300 +(q5 x.1 1*qi ((q5 x.1 1*SC+299)/300))/300 +(q5 x.1 2*qi ((q5 x.1 2*SC+299)/300))/300):Nat):G)/SC-(Z0:G)/SC by ring]
 linarith [show (((kx x.1:G)-((((q5 x.1 0*qi ((q5 x.1 0*SC+299)/300))/300:Nat):G) +(((q5 x.1 1*qi ((q5 x.1 1*SC+299)/300))/300:Nat):G) +(((q5 x.1 2*qi ((q5 x.1 2*SC+299)/300))/300:Nat):G)))-(Z0:G))/SC = ((kx x.1:G)-Z0)/SC -(((q5 x.1 0*qi ((q5 x.1 0*SC+299)/300))/300:Nat):G)/SC -(((q5 x.1 1*qi ((q5 x.1 1*SC+299)/300))/300:Nat):G)/SC -(((q5 x.1 2*qi ((q5 x.1 2*SC+299)/300))/300:Nat):G)/SC by ring]
lemma jz (h9:Nat->Nat->Nat) (q:∀ x k:O,h9 x.1 k.1 ∈ ({12,15,63,100,120,165,225}:Finset Nat)) (xa xb k:O) (t i ga gb:Nat) (g3:t<=i) (h5:i<=SC) (r:G) (g6:(t:G)/SC<=r) (g7:r<=(i:G)/SC) :
   let ka:=h9 xa.1 k.1;let kb:=h9 xb.1 k.1
   let v:G:=r*((ka:G)/300)+(1-r)*((kb:G)/300)
   match kl h9 xa.1 xb.1 t i k.1 ga gb with
   | P2.mk g8 g9=>
    v*log v<= r*(((g8:G)-(ga:G)-2*(Z1:G))/SC) +(1-r)*(((g9:G)-(gb:G)-2*(Z1:G))/SC):=by
 intro ka kb v
 have a:(0:G)<(SC:G):=by dsimp [SC];positivity
 have k0:0<=r:=_lt (by positivity) g6
 have u1:r<=1:=_lt g7 (by rw [div_le_one a];exact Nat.cast_le.mpr h5)
 have y:ka<=300:=by have h:=q xa k;simp only [Finset.mem_insert,Finset.mem_singleton] at h;dsimp [ka];omega
 have z:kb<=300:=by have h:=q xb k;simp only [Finset.mem_insert,Finset.mem_singleton] at h;dsimp [kb];omega
 unfold kl
 dsimp only
 cases h:_E ka kb
 · have u6:ka≠kb:=fun g2=> by rw [g2,_er] at h;cases h
   simp only [cond_false]
   set n1:=t*ka+(SC-t)*kb
   set n2:=i*ka+(SC-i)*kb
   set j:=qy (n1/300) (n2/300)
   set e:=qy SC (zd ((n1+299)/300) ((n2+299)/300))
   have b:(j:G)/SC<=v/\v<=(e:G)/SC:=by
    have h1:(n1:G)/300/SC=((t:G)/SC)*((ka:G)/300)+(1-(t:G)/SC)*((kb:G)/300):=by
      dsimp [n1];rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (_lt g3 h5)];field_simp [_ng a]
    have h2:(n2:G)/300/SC=((i:G)/SC)*((ka:G)/300)+(1-(i:G)/SC)*((kb:G)/300):=by
      dsimp [n2];rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h5];field_simp [_ng a]
    have h6:min ((n1:G)/300/SC) ((n2:G)/300/SC)<=v:=by
      rw [h1,h2];dsimp [v]
      by_cases hkab:(kb:G)<=(ka:G)
      · exact _lt (min_le_left _ _) (by nlinarith)
      · exact _lt (min_le_right _ _) (by nlinarith)
    have h7:v<=max ((n1:G)/300/SC) ((n2:G)/300/SC):=by
      rw [h1,h2];dsimp [v]
      by_cases hkab:(kb:G)<=(ka:G)
      · exact _lt (by nlinarith) (le_max_right _ _)
      · exact _lt (by nlinarith) (le_max_left _ _)
    have g0:v<=1:=by
      dsimp [v];have u2:(ka:G)/300<=1:=by rw [div_le_one (by norm_num)];exact_mod_cast y
      have u3:(kb:G)/300<=1:=by rw [div_le_one (by norm_num)];exact_mod_cast z
      nlinarith
    constructor
    · dsimp [j];rw [zu,Nat.cast_min,wa _ _ (_lo a)]
      refine _lt (min_le_min ?_ ?_) h6
      · exact _dl (q0 n1 300 (by omega)) (_lo a)
      · exact _dl (q0 n2 300 (by omega)) (_lo a)
    · dsimp [e];rw [zu,wy,Nat.cast_min,wa _ _ (_lo a),_ds (_ng a),Nat.cast_max,kd _ _ (_lo a)];apply le_min g0
      refine _lt h7 (max_le_max ?_ ?_)
      · have:=qq n1 300 (by omega);rw [show n1+300-1=n1+299 by omega] at this
        exact _dl this (_lo a)
      · have:=qq n2 300 (by omega);rw [show n2+300-1=n2+299 by omega] at this
        exact _dl this (_lo a)
   have h0:j<=e:= Nat.cast_le.mp ((div_le_div_iff_of_pos_right a).mp (_lt b.1 b.2))
   have h4:e<=SC:=by dsimp [e];rw [zu];exact min_le_left _ _
   have g1:=xd j e h0 h4
   cases u0:wv j e with
   | mk b0o so=>
    rw [u0] at g1
    have u7:=g1 v b.1 b.2
    have h8:∀ (kk:Nat),kk<=300-> (((so:G)-(Z1:G))/SC)*((kk:G)/300)+(Z1:G)/SC<= ((((so*kk+(300-kk)*Z1+299)/300:Nat):G))/SC:=by
      intro kk hkk;have h1:=qq (so*kk+(300-kk)*Z1) 300 (by omega)
      have h2:so*kk+(300-kk)*Z1+300-1=so*kk+(300-kk)*Z1+299:=(by omega);rw [h2] at h1
      have h3:=_dl h1 (_lo a);push_cast [Nat.cast_sub hkk] at h3;linarith [show ((so:G)*kk+(300-(kk:G))*Z1)/300/SC = (((so:G)-Z1)/SC)*((kk:G)/300)+(Z1:G)/SC by ring]
    have k1:=h8 ka y
    have k2:=h8 kb z
    change v*log v<= r*((((ga+b0o+(so*ka+(300-ka)*Z1+299)/300:Nat):G)-ga-2*Z1)/SC) +(1-r)*((((gb+b0o+(so*kb+(300-kb)*Z1+299)/300:Nat):G)-gb-2*Z1)/SC)
    push_cast
    have u4:=_ml k1 k0
    have u5:=_ml k2 (by linarith:0<=1-r)
    have k3:((b0o:G)-Z1)/SC+(((so:G)-Z1)/SC)*v = r*(((b0o:G)-Z1)/SC+(((so:G)-Z1)/SC)*((ka:G)/300)) +(1-r)*(((b0o:G)-Z1)/SC+(((so:G)-Z1)/SC)*((kb:G)/300)):=by
      dsimp [v];ring
    have g4:(((ga:G)+b0o+((so*ka+(300-ka)*Z1+299)/300:Nat)-ga-2*Z1)/SC) = ((b0o:G)-Z1)/SC+((((so*ka+(300-ka)*Z1+299)/300:Nat):G)/SC-(Z1:G)/SC):=by ring
    have g5:(((gb:G)+b0o+((so*kb+(300-kb)*Z1+299)/300:Nat)-gb-2*Z1)/SC) = ((b0o:G)-Z1)/SC+((((so*kb+(300-kb)*Z1+299)/300:Nat):G)/SC-(Z1:G)/SC):=by ring
    rw [g4,g5];linarith
 · have g2:ka=kb:=Nat.eq_of_beq_eq_true h;simp only [cond_true];have hv:v=(ka:G)/300:=(by dsimp [v];rw [g2];ring);rw [hv]
   have u8:=qae ka (q xa k)
   change ((ka:G)/300)*log ((ka:G)/300)<= r*((((ga+k9 ka:Nat):G)-ga-2*Z1)/SC) +(1-r)*((((gb+k9 ka:Nat):G)-gb-2*Z1)/SC)
   push_cast
   linarith [show r*(((ga:G)+k9 ka-ga-2*Z1)/SC) +(1-r)*(((gb:G)+k9 ka-gb-2*Z1)/SC)=((k9 ka:G)-2*Z1)/SC by ring]
lemma k4 (a:Nat->Nat->Nat) (i:∀ x k:O,a x.1 k.1 ∈ ({12,15,63,100,120,165,225}:Finset Nat)) (h7:∀ x:O,a x.1 0+a x.1 1+a x.1 2=300) (xa xb:O) (j b:Nat) (v:j<=b) (y:b<=SC) (pa pb:G) (g6:0<=pa) (k0:0<=pb) (hq:0<pa+pb) (h8:(j:G)/SC<=pa/(pa+pb)) (h9:pa/(pa+pb)<=(b:G)/SC) : match wb a xa.1 xb.1 j b with
  | P2.mk ga gb=> ∑ k:O,(pa*((a xa.1 k.1:G)/300)+pb*((a xb.1 k.1:G)/300)) * log (pa*((a xa.1 k.1:G)/300)+pb*((a xb.1 k.1:G)/300))<= (pa+pb)*log (pa+pb) + pa*(((ga:G)-6*(Z1:G))/SC)+pb*(((gb:G)-6*(Z1:G))/SC):=by
 set q:=pa+pb
 set r:=pa/q
 have g0:q*r=pa:=mul_div_cancel₀ pa (_ng hq)
 have h6:q*(1-r)=pb:=by
  have:q*(1-r)=q-q*r:=by ring
  rw [this,g0];dsimp [q];ring
 have e:∀ x:O,∑ k:O,((a x.1 k.1:G)/300)=1:=fun x=> by
  rw [_f3];dsimp only [Fin.val_zero,Fin.val_one,Fin.val_two]
  have h:((a x.1 0+a x.1 1+a x.1 2:Nat):G)=300:=by exact_mod_cast h7 x
  push_cast at h;linarith
 have t:∀ x k:O,(0:G)<(a x.1 k.1:G)/300:=fun x k=> by
  have hm:=i x k
  have k1:0<a x.1 k.1:=by simp only [Finset.mem_insert,Finset.mem_singleton] at hm;omega
  positivity
 have z : ∑ k:O,(pa*((a xa.1 k.1:G)/300)+pb*((a xb.1 k.1:G)/300)) *log (pa*((a xa.1 k.1:G)/300)+pb*((a xb.1 k.1:G)/300)) = q*log q+q * ∑ k:O,(r*((a xa.1 k.1:G)/300)+(1-r)*((a xb.1 k.1:G)/300)) *log (r*((a xa.1 k.1:G)/300)+(1-r)*((a xb.1 k.1:G)/300)):=by
  have h4:∀ k:O,0<r*((a xa.1 k.1:G)/300)+(1-r)*((a xb.1 k.1:G)/300):=fun k=> by
   have g7:0<=r:=_dn g6 (_lo hq)
   have g4:0<=1-r:=by
     have:r<=1:=(div_le_one hq).mpr (by linarith)
     linarith
   have ha:=t xa k;have hb:=t xb k
   by_cases hrp:0<r
   · linarith [mul_pos hrp ha,_mn g4 (_lo hb)]
   · have g5:r=0:=_la (not_lt.mp hrp) g7;rw [g5];simp [hb]
  have h5:∑ k:O,(r*((a xa.1 k.1:G)/300)+(1-r)*((a xb.1 k.1:G)/300))=1:=by
   rw [_sa,← _ms,← _ms,e xa,e xb];ring
  calc
   (∑ k:O,(pa*((a xa.1 k.1:G)/300)+pb*((a xb.1 k.1:G)/300)) *log (pa*((a xa.1 k.1:G)/300)+pb*((a xb.1 k.1:G)/300))) = ∑ k:O,(q*(r*((a xa.1 k.1:G)/300)+(1-r)*((a xb.1 k.1:G)/300))) *log (q*(r*((a xa.1 k.1:G)/300)+(1-r)*((a xb.1 k.1:G)/300))):=by
      refine _sr (fun k _=>?_)
      have:pa*((a xa.1 k.1:G)/300)+pb*((a xb.1 k.1:G)/300) = q*(r*((a xa.1 k.1:G)/300)+(1-r)*((a xb.1 k.1:G)/300)):=by
       rw [mul_add,← mul_assoc,← mul_assoc,g0,h6]
      rw [this]
   _ = ∑ k:O,(q*(r*((a xa.1 k.1:G)/300)+(1-r)*((a xb.1 k.1:G)/300))*log q +q*((r*((a xa.1 k.1:G)/300)+(1-r)*((a xb.1 k.1:G)/300)) *log (r*((a xa.1 k.1:G)/300)+(1-r)*((a xb.1 k.1:G)/300)))):=by
      refine _sr (fun k _=>?_)
      rw [_lm (_ng hq) (_ng (h4 k))];ring
   _ = q*log q+q * ∑ k:O,(r*((a xa.1 k.1:G)/300)+(1-r)*((a xb.1 k.1:G)/300)) *log (r*((a xa.1 k.1:G)/300)+(1-r)*((a xb.1 k.1:G)/300)):=by
      rw [_sa,← _ms];congr 1
      calc
       (∑ k:O,q*(r*((a xa.1 k.1:G)/300)+(1-r)*((a xb.1 k.1:G)/300))*log q) = (q*log q) * ∑ k:O,(r*((a xa.1 k.1:G)/300)+(1-r)*((a xb.1 k.1:G)/300)):=by
        rw [_ms];refine _sr (fun k _=> by ring)
       _ = q*log q:=by rw [h5,_mo]
 unfold wb
 have g1:=jz a i xa xb 0 j b 0 0 v y r h8 h9
 dsimp only [Fin.val_zero] at g1
 cases h0:kl a xa.1 xb.1 j b 0 0 0 with
 | mk ga0 gb0=>
  dsimp only;rw [h0] at g1
  have g2:=jz a i xa xb 1 j b ga0 gb0 v y r h8 h9
  dsimp only [Fin.val_one] at g2
  cases h1:kl a xa.1 xb.1 j b 1 ga0 gb0 with
  | mk ga1 gb1=>
   dsimp only;rw [h1] at g2;have g3:=jz a i xa xb 2 j b ga1 gb1 v y r h8 h9;dsimp only [Fin.val_two] at g3
   cases h2:kl a xa.1 xb.1 j b 2 ga1 gb1 with
   | mk ga2 gb2=>
     dsimp only;rw [h2] at g3;rw [z,_f3]
     have h3 : (r*((a xa.1 0:G)/300)+(1-r)*((a xb.1 0:G)/300)) *log (r*((a xa.1 0:G)/300)+(1-r)*((a xb.1 0:G)/300)) +(r*((a xa.1 1:G)/300)+(1-r)*((a xb.1 1:G)/300)) *log (r*((a xa.1 1:G)/300)+(1-r)*((a xb.1 1:G)/300)) +(r*((a xa.1 2:G)/300)+(1-r)*((a xb.1 2:G)/300)) *log (r*((a xa.1 2:G)/300)+(1-r)*((a xb.1 2:G)/300))<= r*(((ga2:G)-6*(Z1:G))/SC)+(1-r)*(((gb2:G)-6*(Z1:G))/SC):=by
      dsimp only at g1 g2 g3;have:r*(((ga0:G)-(0:Nat)-2*Z1)/SC)+r*(((ga1:G)-ga0-2*Z1)/SC) +r*(((ga2:G)-ga1-2*Z1)/SC)=r*(((ga2:G)-6*Z1)/SC):=(by push_cast;ring);have:(1-r)*(((gb0:G)-(0:Nat)-2*Z1)/SC)+(1-r)*(((gb1:G)-gb0-2*Z1)/SC) +(1-r)*(((gb2:G)-gb1-2*Z1)/SC)=(1-r)*(((gb2:G)-6*Z1)/SC):=(by push_cast;ring);linarith
     have g8:=_ml h3 (_lo hq)
     have g9:q*(r*(((ga2:G)-6*Z1)/SC)+(1-r)*(((gb2:G)-6*Z1)/SC)) = pa*(((ga2:G)-6*Z1)/SC)+pb*(((gb2:G)-6*Z1)/SC):=by
      rw [mul_add,← mul_assoc,← mul_assoc,g0,h6]
     dsimp only [Fin.val_zero,Fin.val_one,Fin.val_two];linarith
lemma vq (c0 c1 c2 ol0 ol1 ol2:Nat) (y:O) (hc:c0+c1+c2=SC) (p:O->G) (hp:qf p) :
  let qY:G:=qb qh p y
  let a:=zd 1 ((c0*q5 0 y.1+c1*q5 1 y.1+c2*q5 2 y.1)/300)
  (1<=a/\a<=SC/\a=(c0*q5 0 y.1+c1*q5 1 y.1+c2*q5 2 y.1)/300)/\
  match x9 c0 c1 c2 y.1 ol0 ol1 ol2 with
  | P3.mk v x z=>
   (1/2:G)*(qY*(-log ((a:G)/SC)))<= p 0*(((v:G)-ol0)/SC)+p 1*(((x:G)-ol1)/SC)+p 2*(((z:G)-ol2)/SC):=by
 intro qY a
 have j:(0:G)<(SC:G):=by dsimp [SC];positivity
 have h3:12*SC<=c0*q5 0 y.1+c1*q5 1 y.1+c2*q5 2 y.1:=by
  have h0:=xx 0 y;have h1:=xx 1 y;have h2:=xx 2 y
  dsimp only [Fin.val_zero,Fin.val_one,Fin.val_two] at h0 h1 h2
  nlinarith
 have h4:c0*q5 0 y.1+c1*q5 1 y.1+c2*q5 2 y.1<=300*SC:=by
  have h0:q5 0 y.1<=300:=by have:=w4 0;dsimp only [Fin.val_zero] at this;fin_cases y <;> dsimp <;> omega
  have h1:q5 1 y.1<=300:=by have:=w4 1;dsimp only [Fin.val_one] at this;fin_cases y <;> dsimp <;> omega
  have h2:q5 2 y.1<=300:=by have:=w4 2;dsimp only [Fin.val_two] at this;fin_cases y <;> dsimp <;> omega
  nlinarith
 have h5:1<=(c0*q5 0 y.1+c1*q5 1 y.1+c2*q5 2 y.1)/300:=by dsimp [SC] at *;omega
 have e:a=(c0*q5 0 y.1+c1*q5 1 y.1+c2*q5 2 y.1)/300:=by
  dsimp [a];rw [wy];omega
 have q:1<=a:=by omega
 have h:a<=SC:=by rw [e];omega
 refine ⟨⟨q,h,e⟩,?_⟩
 unfold x9
 have h6:=zr a q h
 have i:qY=p 0*((q5 0 y.1:G)/300)+p 1*((q5 1 y.1:G)/300)+p 2*((q5 2 y.1:G)/300):=by
  dsimp [qY,qb,qh];rw [_f3];rfl
 have r:0<=qY:=by
  rw [i];have:=hp.1 0;have:=hp.1 1;have:=hp.1 2;positivity
 have t:(1/2:G)*(qY*(-log ((a:G)/SC)))<= (1/2:G)*(qY*((qd a:G)/SC)):= _ml (_ml h6 r) (by norm_num)
 have b:∀ k:Nat,(1/2:G)*(((k:G)/300)*((qd a:G)/SC))<= ((((qd a*k+599)/600:Nat):G))/SC:=by
  intro k
  have h1:=qq (qd a*k) 600 (by omega)
  rw [show qd a*k+600-1=qd a*k+599 by omega] at h1
  have h2:=_dl h1 (_lo j)
  push_cast at h2
  linarith [show (qd a:G)*k/600/SC=(1/2:G)*(((k:G)/300)*((qd a:G)/SC)) by ring]
 change (1/2:G)*(qY*(-log ((a:G)/SC)))<= p 0*((((ol0+(qd a*q5 0 y.1+599)/600:Nat):G)-ol0)/SC) +p 1*((((ol1+(qd a*q5 1 y.1+599)/600:Nat):G)-ol1)/SC) +p 2*((((ol2+(qd a*q5 2 y.1+599)/600:Nat):G)-ol2)/SC)
 push_cast
 have h7:=_ml (b (q5 0 y.1)) (hp.1 0)
 have h8:=_ml (b (q5 1 y.1)) (hp.1 1)
 have h9:=_ml (b (q5 2 y.1)) (hp.1 2)
 rw [i] at t ⊢
 rw [show (((ol0:G)+((qd a*q5 0 y.1+599)/600:Nat))-ol0)/SC = (((qd a*q5 0 y.1+599)/600:Nat):G)/SC by ring,show (((ol1:G)+((qd a*q5 1 y.1+599)/600:Nat))-ol1)/SC = (((qd a*q5 1 y.1+599)/600:Nat):G)/SC by ring,show (((ol2:G)+((qd a*q5 2 y.1+599)/600:Nat))-ol2)/SC = (((qd a*q5 2 y.1+599)/600:Nat):G)/SC by ring]
 linarith [show (1/2:G)*((p 0*((q5 0 y.1:G)/300)+p 1*((q5 1 y.1:G)/300) +p 2*((q5 2 y.1:G)/300))*((qd a:G)/SC)) = p 0*((1/2:G)*(((q5 0 y.1:G)/300)*((qd a:G)/SC))) +p 1*((1/2:G)*(((q5 1 y.1:G)/300)*((qd a:G)/SC))) +p 2*((1/2:G)*(((q5 2 y.1:G)/300)*((qd a:G)/SC))) by ring]
lemma vr (l0 l1 l2 h0 h1 h2 oi ol0 ol1 ol2:Nat) (z:O) (p:O->G) (hp:qf p) (g1:(l0:G)/SC<=p 0) (g2:p 0<=(h0:G)/SC) (g3:(l1:G)/SC<=p 1) (g4:p 1<=(h1:G)/SC) (g5:(l2:G)/SC<=p 2) (g6:p 2<=(h2:G)/SC) :
  let qZ:G:=qb qj p z
  match va l0 l1 l2 h0 h1 h2 z.1 oi ol0 ol1 ol2 with
  | P4.mk g7 h5 h6 h7=>
   (1/2:G)*(qZ*log qZ)<= (((g7:G)-oi-16*(SC:G))/SC) +p 0*(((h5:G)-ol0-16*(SC:G))/SC) +p 1*(((h6:G)-ol1-16*(SC:G))/SC) +p 2*(((h7:G)-ol2-16*(SC:G))/SC):=by
 intro qZ
 have a:(0:G)<(SC:G):=by dsimp [SC];positivity
 have h8:(Z1:G)=32*(SC:G):=by dsimp [Z1,SC];norm_num
 have e:qZ=p 0*((zz 0 z.1:G)/300)+p 1*((zz 1 z.1:G)/300)+p 2*((zz 2 z.1:G)/300):=by
  dsimp [qZ,qb,qj];rw [_f3];rfl
 have b:∀ x:O,zz x.1 z.1<=300:=fun x=> by have:=xl x;fin_cases z <;> dsimp <;> omega
 set tl:=(l0*zz 0 z.1+l1*zz 1 z.1+l2*zz 2 z.1)/300
 set th:=qy SC ((h0*zz 0 z.1+h1*zz 1 z.1+h2*zz 2 z.1+299)/300)
 have j:(tl:G)/SC<=qZ:=by
  have h:=q0 (l0*zz 0 z.1+l1*zz 1 z.1+l2*zz 2 z.1) 300 (by omega)
  have r:=_dl h (_lo a)
  push_cast at r;rw [e]
  have c0:=_mr g1 (show (0:G)<=(zz 0 z.1:G)/300 by positivity)
  have c1:=_mr g3 (show (0:G)<=(zz 1 z.1:G)/300 by positivity)
  have c2:=_mr g5 (show (0:G)<=(zz 2 z.1:G)/300 by positivity)
  linarith [show ((l0:G)*zz 0 z.1+l1*zz 1 z.1+l2*zz 2 z.1)/300/SC = ((l0:G)/SC)*((zz 0 z.1:G)/300)+((l1:G)/SC)*((zz 1 z.1:G)/300) +((l2:G)/SC)*((zz 2 z.1:G)/300) by ring]
 have t:qZ<=1:=by
  rw [e]
  have h9:=hp.2;rw [_f3] at h9
  have g9:(zz 0 z.1:G)/300<=1:=by rw [div_le_one (by norm_num)];exact_mod_cast b 0
  have k0:(zz 1 z.1:G)/300<=1:=by rw [div_le_one (by norm_num)];exact_mod_cast b 1
  have k1:(zz 2 z.1:G)/300<=1:=by rw [div_le_one (by norm_num)];exact_mod_cast b 2
  have:=hp.1 0;have:=hp.1 1;have:=hp.1 2;nlinarith
 have q:qZ<=(th:G)/SC:=by
  dsimp [th];rw [zu,Nat.cast_min,wa _ _ (_lo a),_ds (_ng a)]
  apply le_min t
  have h:=qq (h0*zz 0 z.1+h1*zz 1 z.1+h2*zz 2 z.1) 300 (by omega)
  rw [show h0*zz 0 z.1+h1*zz 1 z.1+h2*zz 2 z.1+300-1 = h0*zz 0 z.1+h1*zz 1 z.1+h2*zz 2 z.1+299 by omega] at h
  have r:=_dl h (_lo a)
  push_cast at r;rw [e]
  have c0:=_mr g2 (show (0:G)<=(zz 0 z.1:G)/300 by positivity)
  have c1:=_mr g4 (show (0:G)<=(zz 1 z.1:G)/300 by positivity)
  have c2:=_mr g6 (show (0:G)<=(zz 2 z.1:G)/300 by positivity)
  linarith [show ((h0:G)*zz 0 z.1+h1*zz 1 z.1+h2*zz 2 z.1)/300/SC = ((h0:G)/SC)*((zz 0 z.1:G)/300)+((h1:G)/SC)*((zz 1 z.1:G)/300) +((h2:G)/SC)*((zz 2 z.1:G)/300) by ring]
 have v:tl<=th:=Nat.cast_le.mp ((div_le_div_iff_of_pos_right a).mp (_lt j q))
 have y:th<=SC:=by dsimp [th];rw [zu];exact min_le_left _ _
 unfold va
 have h3:=xd tl th v y
 dsimp only
 cases g8:wv tl th with
 | mk b0o so=>
  dsimp only;rw [g8] at h3
  have g0:=_ml (h3 qZ j q) (by norm_num:(0:G)<=1/2)
  have h4:(1/2:G)*(((b0o:G)-Z1)/SC)<=((((b0o+1)/2:Nat):G)-16*SC)/SC:=by
   have h:=qq b0o 2 (by omega)
   rw [show b0o+2-1=b0o+1 by omega] at h
   have r:=_dl h (_lo a)
   push_cast at r;rw [h8]
   linarith [show (1/2:G)*(((b0o:G)-32*SC)/SC)=(b0o:G)/2/SC-16*(SC:G)/SC by ring,show ((((b0o+1)/2:Nat):G)-16*SC)/SC=(((b0o+1)/2:Nat):G)/SC-16*(SC:G)/SC by ring]
  have i:∀ k:Nat,k<=300-> (1/2:G)*((((so:G)-Z1)/SC)*((k:G)/300))<= ((((so*k+(300-k)*Z1+599)/600:Nat):G)-16*SC)/SC:=by
   intro k hk
   have h1:=qq (so*k+(300-k)*Z1) 600 (by omega)
   rw [show so*k+(300-k)*Z1+600-1=so*k+(300-k)*Z1+599 by omega] at h1
   have h2:=_dl h1 (_lo a)
   push_cast [Nat.cast_sub hk] at h2
   rw [h8] at h2 ⊢
   linarith [show ((so:G)*k+(300-(k:G))*(32*SC))/600/SC-16*SC/SC = (1/2:G)*((((so:G)-32*SC)/SC)*((k:G)/300)) by field_simp [_ng a];ring,show ((((so*k+(300-k)*Z1+599)/600:Nat):G)-16*SC)/SC = (((so*k+(300-k)*Z1+599)/600:Nat):G)/SC-16*SC/SC by ring]
  change (1/2:G)*(qZ*log qZ)<= ((((oi+(b0o+1)/2:Nat):G)-oi-16*SC)/SC) +p 0*((((ol0+(so*zz 0 z.1+(300-zz 0 z.1)*Z1+599)/600:Nat):G)-ol0-16*SC)/SC) +p 1*((((ol1+(so*zz 1 z.1+(300-zz 1 z.1)*Z1+599)/600:Nat):G)-ol1-16*SC)/SC) +p 2*((((ol2+(so*zz 2 z.1+(300-zz 2 z.1)*Z1+599)/600:Nat):G)-ol2-16*SC)/SC)
  push_cast
  have c0:=_ml (i (zz 0 z.1) (b 0)) (hp.1 0)
  have c1:=_ml (i (zz 1 z.1) (b 1)) (hp.1 1)
  have c2:=_ml (i (zz 2 z.1) (b 2)) (hp.1 2)
  rw [e] at g0 ⊢
  rw [show (((oi:G)+((b0o+1)/2:Nat))-oi-16*SC)/SC=((((b0o+1)/2:Nat):G)-16*SC)/SC by ring,show (((ol0:G)+((so*zz 0 z.1+(300-zz 0 z.1)*Z1+599)/600:Nat))-ol0-16*SC)/SC = ((((so*zz 0 z.1+(300-zz 0 z.1)*Z1+599)/600:Nat):G)-16*SC)/SC by ring,show (((ol1:G)+((so*zz 1 z.1+(300-zz 1 z.1)*Z1+599)/600:Nat))-ol1-16*SC)/SC = ((((so*zz 1 z.1+(300-zz 1 z.1)*Z1+599)/600:Nat):G)-16*SC)/SC by ring,show (((ol2:G)+((so*zz 2 z.1+(300-zz 2 z.1)*Z1+599)/600:Nat))-ol2-16*SC)/SC = ((((so*zz 2 z.1+(300-zz 2 z.1)*Z1+599)/600:Nat):G)-16*SC)/SC by ring]
  linarith only [g0,h4,c0,c1,c2,show (1/2:G)*(((b0o:G)-Z1)/SC+(((so:G)-Z1)/SC) *(p 0*((zz 0 z.1:G)/300)+p 1*((zz 1 z.1:G)/300)+p 2*((zz 2 z.1:G)/300))) = (1/2:G)*(((b0o:G)-Z1)/SC) +p 0*((1/2:G)*((((so:G)-Z1)/SC)*((zz 0 z.1:G)/300))) +p 1*((1/2:G)*((((so:G)-Z1)/SC)*((zz 1 z.1:G)/300))) +p 2*((1/2:G)*((((so:G)-Z1)/SC)*((zz 2 z.1:G)/300))) by ring]
lemma qbl (l0 l1 l2 h0 h1 h2:Nat) (u9:l0<=h0) (v0:l1<=h1) (v1:l2<=h2) (v2:l0+l1+l2<=SC) (v3:SC<=h0+h1+h2) (p:O->G) (hp:qf p) (k:(l0:G)/SC<=p 0) (q:p 0<=(h0:G)/SC) (r:(l1:G)/SC<=p 1) (t:p 1<=(h1:G)/SC) (v:(l2:G)/SC<=p 2) (z:p 2<=(h2:G)/SC) : qbd qh qj z5 p<=((xu l0 l1 l2 h0 h1 h2:G)-98*(SC:G))/SC:=by
 have e:(0:G)<(SC:G):=(by dsimp [SC];positivity);have e3:(Z0:G)=2*(SC:G):=(by dsimp [Z0,SC];norm_num);have h4:p 0+p 1+p 2=1:=(by have:=hp.2;rwa [_f3] at this);unfold xu
 have i:=qde l0 l1 l2 h0 h1 h2 u9 v0 v1 v2 v3
 cases hc:qb6 l0 l1 l2 h0 h1 h2 with
 | mk c0 c1 c2=>
  dsimp only;rw [hc] at i;dsimp only at i;have g5:=vq c0 c1 c2 (zs 0) (zs 1) (zs 2) 0 i p hp;dsimp only [Fin.val_zero] at g5
  cases e6:x9 c0 c1 c2 0 (zs 0) (zs 1) (zs 2) with
  | mk a0 a1 a2=>
   dsimp only;rw [e6] at g5;have g6:=vq c0 c1 c2 a0 a1 a2 1 i p hp;dsimp only [Fin.val_one] at g6
   cases e7:x9 c0 c1 c2 1 a0 a1 a2 with
   | mk b0 b1 b2=>
    dsimp only;rw [e7] at g6;have g7:=vq c0 c1 c2 b0 b1 b2 2 i p hp;dsimp only [Fin.val_two] at g7
    cases e8:x9 c0 c1 c2 2 b0 b1 b2 with
    | mk d0 d1 d2=>
     dsimp only;rw [e8] at g7;have g8:=vr l0 l1 l2 h0 h1 h2 0 d0 d1 d2 0 p hp k q r t v z;dsimp only [Fin.val_zero] at g8
     cases e9:va l0 l1 l2 h0 h1 h2 0 0 d0 d1 d2 with
     | mk oi0 e0 e1 e2=>
      dsimp only;rw [e9] at g8;have g9:=vr l0 l1 l2 h0 h1 h2 oi0 e0 e1 e2 1 p hp k q r t v z;dsimp only [Fin.val_one] at g9
      cases a3:va l0 l1 l2 h0 h1 h2 1 oi0 e0 e1 e2 with
      | mk oi1 f0 f1 f2=>
       dsimp only;rw [a3] at g9;have k0:=vr l0 l1 l2 h0 h1 h2 oi1 f0 f1 f2 2 p hp k q r t v z;dsimp only [Fin.val_two] at k0
       cases a4:va l0 l1 l2 h0 h1 h2 2 oi1 f0 f1 f2 with
       | mk oi2 g0 g1 g2=>
        dsimp only;rw [a4] at k0
        let cY:O->G:=fun y=>((zd 1 ((c0*q5 0 y.1+c1*q5 1 y.1+c2*q5 2 y.1)/300):Nat):G)/SC
        have h5:qf (qb qh p):=by
         refine ⟨fun y=>_sn (fun x _=>_mn (hp.1 x) (by dsimp [qh];positivity)),?_⟩
         dsimp [qb];rw [_cm]
         have e4:∀ x:O,∑ y:O,qh x y=1:=fun x=> by
          dsimp [qh];rw [_f3];dsimp only [Fin.val_zero,Fin.val_one,Fin.val_two];have h:((q5 x.1 0+q5 x.1 1+q5 x.1 2:Nat):G)=300:=(by exact_mod_cast w4 x);push_cast at h;linarith
         simp_rw [← _ms,e4,_mo];exact hp.2
        have h6:∀ y:O,0<cY y:=fun y=> by
         dsimp [cY];apply _dp _ e;rw [wy];exact Nat.cast_pos.mpr (by omega)
        have h7:∑ y:O,cY y<=1:=by
         rw [_f3];dsimp [cY];rw [g5.1.2.2,g6.1.2.2,g7.1.2.2]
         have h3:(c0*q5 0 0+c1*q5 1 0+c2*q5 2 0)/300 +(c0*q5 0 1+c1*q5 1 1+c2*q5 2 1)/300 +(c0*q5 0 2+c1*q5 1 2+c2*q5 2 2)/300<=SC:=by
          have u4:∀ a b c:Nat,a/300+b/300+c/300<=(a+b+c)/300:=fun a b c=> by omega
          have u6:(c0*q5 0 0+c1*q5 1 0+c2*q5 2 0) +(c0*q5 0 1+c1*q5 1 1+c2*q5 2 1) +(c0*q5 0 2+c1*q5 1 2+c2*q5 2 2)=300*SC:=by
           have s0:=w4 0;have s1:=w4 1;have s2:=w4 2;dsimp only [Fin.val_zero,Fin.val_one,Fin.val_two] at s0 s1 s2
           calc _ = c0*(q5 0 0+q5 0 1+q5 0 2)+c1*(q5 1 0+q5 1 1+q5 1 2)+c2*(q5 2 0+q5 2 1+q5 2 2):=by ring
            _ = c0*300+c1*300+c2*300:=by rw [s0,s1,s2]
            _ = 300*SC:=by omega
          calc _<=_:=u4 _ _ _
           _ = (300*SC)/300:=by rw [u6]
           _ = SC:=by omega
         have:(((c0*q5 0 0+c1*q5 1 0+c2*q5 2 0)/300 +(c0*q5 0 1+c1*q5 1 1+c2*q5 2 1)/300 +(c0*q5 0 2+c1*q5 1 2+c2*q5 2 2)/300:Nat):G)/SC<=(SC:G)/SC:= _dl (Nat.cast_le.mpr h3) (_lo e);push_cast at this;rw [_ds (_ng e)] at this;linarith [show ((((c0*q5 0 0+c1*q5 1 0+c2*q5 2 0)/300:Nat):G) +(((c0*q5 0 1+c1*q5 1 1+c2*q5 2 1)/300:Nat):G) +(((c0*q5 0 2+c1*q5 1 2+c2*q5 2 2)/300:Nat):G))/SC = (((c0*q5 0 0+c1*q5 1 0+c2*q5 2 0)/300:Nat):G)/SC +(((c0*q5 0 1+c1*q5 1 1+c2*q5 2 1)/300:Nat):G)/SC +(((c0*q5 0 2+c1*q5 1 2+c2*q5 2 2)/300:Nat):G)/SC by ring]
        have h8:=_ml (vp h5 h6 h7) (by norm_num:(0:G)<=1/2)
        rw [_f3,mul_add,mul_add] at h8
        have u7:-(1/2:G)*o (qb qj p) = (1/2:G)*(qb qj p 0*log (qb qj p 0)) +(1/2:G)*(qb qj p 1*log (qb qj p 1)) +(1/2:G)*(qb qj p 2*log (qb qj p 2)):=by
         dsimp [o,negMulLog];rw [_f3];ring
        have h9:=_ml (xe 0) (hp.1 0);have g3:=_ml (xe 1) (hp.1 1);have g4:=_ml (xe 2) (hp.1 2);dsimp only [Fin.val_zero,Fin.val_one,Fin.val_two] at h9 g3 g4;have e5:=qb2 g0 g1 g2 l0 l1 l2 h0 h1 h2 (p 0) (p 1) (p 2) h4 k q r t v z;dsimp [qbd];rw [_f3]
        have u5:((oi2:G)-48*SC)/SC +p 0*(((g0:G)-50*SC)/SC)+p 1*(((g1:G)-50*SC)/SC)+p 2*(((g2:G)-50*SC)/SC) = ((oi2:G)/SC+((g0:G)/SC)*p 0+((g1:G)/SC)*p 1+((g2:G)/SC)*p 2)-98:=by
         have h1:(p 0+p 1+p 2)*(50*(SC:G)/SC)=50:=by
          rw [h4,_om,mul_div_assoc,_ds (_ng e),_mo]
         have h2:(48*(SC:G))/SC=48:=(by rw [mul_div_assoc,_ds (_ng e),_mo]);linarith [show p 0*(((g0:G)-50*SC)/SC)+p 1*(((g1:G)-50*SC)/SC)+p 2*(((g2:G)-50*SC)/SC) = ((g0:G)/SC)*p 0+((g1:G)/SC)*p 1+((g2:G)/SC)*p 2-(p 0+p 1+p 2)*(50*(SC:G)/SC) by ring,show ((oi2:G)-48*SC)/SC=(oi2:G)/SC-(48*(SC:G))/SC by ring]
        set m3:=qbk g0 g1 g2 l0 l1 l2 h0 h1 h2
        have u8:((J oi2 m3:G)-98*(SC:G))/SC = (oi2:G)/SC+(m3:G)/SC-98:=by
         change (((oi2+m3:Nat):G)-98*(SC:G))/SC=_
         push_cast;field_simp [_ng e]
        change _<=((J oi2 m3:G)-98*(SC:G))/SC
        rw [u8];have u1:=g5.2;have u2:=g6.2;have u3:=g7.2;dsimp only at u1 u2 u3 g8 g9 k0;dsimp only [cY,Fin.val_zero,Fin.val_one,Fin.val_two] at h8;rw [e3] at h9 g3 g4;have k1:(((oi0:G)-(0:Nat)-16*SC)/SC)+(((oi1:G)-oi0-16*SC)/SC) +(((oi2:G)-oi1-16*SC)/SC)=((oi2:G)-48*SC)/SC:=(by push_cast;ring);have k2:p 0*(((zs 0:G)-2*SC)/SC)+p 0*(((a0:G)-zs 0)/SC) +p 0*(((b0:G)-a0)/SC)+p 0*(((d0:G)-b0)/SC)+p 0*(((e0:G)-d0-16*SC)/SC) +p 0*(((f0:G)-e0-16*SC)/SC)+p 0*(((g0:G)-f0-16*SC)/SC)=p 0*(((g0:G)-50*SC)/SC):=(by ring);have k3:p 1*(((zs 1:G)-2*SC)/SC)+p 1*(((a1:G)-zs 1)/SC) +p 1*(((b1:G)-a1)/SC)+p 1*(((d1:G)-b1)/SC)+p 1*(((e1:G)-d1-16*SC)/SC) +p 1*(((f1:G)-e1-16*SC)/SC)+p 1*(((g1:G)-f1-16*SC)/SC)=p 1*(((g1:G)-50*SC)/SC):=(by ring);have u0:p 2*(((zs 2:G)-2*SC)/SC)+p 2*(((a2:G)-zs 2)/SC) +p 2*(((b2:G)-a2)/SC)+p 2*(((d2:G)-b2)/SC)+p 2*(((e2:G)-d2-16*SC)/SC) +p 2*(((f2:G)-e2-16*SC)/SC)+p 2*(((g2:G)-f2-16*SC)/SC)=p 2*(((g2:G)-50*SC)/SC):=(by ring);have j:p 0*(z5 0-o (qh 0))+p 1*(z5 1-o (qh 1))+p 2*(z5 2-o (qh 2)) = (p 0*z5 0+p 1*z5 1+p 2*z5 2)-(p 0*o (qh 0)+p 1*o (qh 1)+p 2*o (qh 2)):=(by ring);linarith only [h8,u7,h9,g3,g4,u1,u2,u3,g8,g9,k0,e5,u5,k1,k2,k3,u0,j]
lemma qao (fuel w rem:Nat) (ws:List Nat) (l0 l1 l2 h0 h1 h2:Nat) (a:qc1 (qx fuel w rem ws l0 l1 l2 h0 h1 h2)=true) (p:O->G) (hp:qf p) (h9:(l0:G)/SC<=p 0) (g0:p 0<=(h0:G)/SC) (g1:(l1:G)/SC<=p 1) (g2:p 1<=(h1:G)/SC) (g3:(l2:G)/SC<=p 2) (g4:p 2<=(h2:G)/SC) : qbd qh qj z5 p<=j6:=by
 induction fuel generalizing w rem ws l0 l1 l2 h0 h1 h2 with
 | zero=>
  have h0:qx 0 w rem ws l0 l1 l2 h0 h1 h2=CRes.fail:=rfl;rw [h0] at a;cases a
 | succ fuel ih=>
  have q:(0:G)<(SC:G):=(by dsimp [SC];positivity);have y:p 0+p 1+p 2=1:=(by have:=hp.2;rwa [_f3] at this);have ht:=qci l0 l1 l2 h0 h1 h2 (p 0) (p 1) (p 2) y h9 g0 g1 g2 g3 g4
  have z:qx (fuel+1) w rem ws l0 l1 l2 h0 h1 h2 =
     let (tok,w,rem,ws):=
       match rem with
       | 0=> match ws with | []=>(7,0,0,[]) | w0 :: ws0=>(Nat.mod w0 4,_D w0 4,26,ws0)
       | r+1=>(Nat.mod w 4,_D w 4,r,ws)
     cond (_E tok 3) (match xt l0 l1 l2 h0 h1 h2 with
        | Box3.empty=>CRes.ok w rem ws
        | Box3.mk l0 l1 l2 h0 h1 h2=>
          cond (_L (xu l0 l1 l2 h0 h1 h2) jw) (CRes.ok w rem ws) CRes.fail)
     (match xt l0 l1 l2 h0 h1 h2 with
      | Box3.empty=>CRes.fail
      | Box3.mk l0 l1 l2 h0 h1 h2=>
        cond (_E tok 0) (let m:=_D (J l0 h0) 2
           match qx fuel w rem ws l0 l1 l2 m h1 h2 with
           | CRes.fail=>CRes.fail
           | CRes.ok w rem ws=>qx fuel w rem ws m l1 l2 h0 h1 h2)
        (cond (_E tok 1) (let m:=_D (J l1 h1) 2
           match qx fuel w rem ws l0 l1 l2 h0 m h2 with
           | CRes.fail=>CRes.fail
           | CRes.ok w rem ws=>qx fuel w rem ws l0 m l2 h0 h1 h2)
        (cond (_E tok 2) (let m:=_D (J l2 h2) 2
           match qx fuel w rem ws l0 l1 l2 h0 h1 m with
           | CRes.fail=>CRes.fail
           | CRes.ok w rem ws=>qx fuel w rem ws l0 l1 m h0 h1 h2)
          CRes.fail))):=rfl
  rw [z] at a
  generalize (match rem with
   | 0=> match ws with | []=>(7,0,0,[]) | w0 :: ws0=>(Nat.mod w0 4,_D w0 4,26,ws0)
   | r+1=>(Nat.mod w 4,_D w 4,r,ws))=tup at a
  rcases tup with ⟨tok,w',rem',ws'⟩;dsimp only at a
  cases t:xt l0 l1 l2 h0 h1 h2 with
  | empty=>rw [t] at ht;exact False.elim ht
  | mk a0 a1 a2 b0 b1 b2=>
   rw [t] at ht;dsimp only at ht;obtain ⟨g7,g8,g9,k0,k1,b,e,h,i,j,k⟩:=ht;rw [t] at a;dsimp only at a
   cases h3:_E tok 3
   · rw [h3,cond_false] at a
     cases h6:_E tok 0
     · rw [h6,cond_false] at a
       cases h7:_E tok 1
       · rw [h7,cond_false] at a
         cases h8:_E tok 2
         · rw [h8,cond_false] at a;cases a
         · rw [h8,cond_true] at a;set m:=_D (J a2 b2) 2
           cases v:qx fuel w' rem' ws' a0 a1 a2 b0 b1 m with
           | fail=>rw [v] at a;cases a
           | ok w1 rem1 ws1=>
             rw [v] at a
             by_cases hpm:p 2<=(m:G)/SC
             · exact ih w' rem' ws' a0 a1 a2 b0 b1 m (by rw [v];rfl) b e h i j hpm
             · exact ih w1 rem1 ws1 a0 a1 m b0 b1 b2 a b e h i (le_of_not_ge hpm) k
       · rw [h7,cond_true] at a;set m:=_D (J a1 b1) 2
         cases v:qx fuel w' rem' ws' a0 a1 a2 b0 m b2 with
         | fail=>rw [v] at a;cases a
         | ok w1 rem1 ws1=>
           rw [v] at a
           by_cases hpm:p 1<=(m:G)/SC
           · exact ih w' rem' ws' a0 a1 a2 b0 m b2 (by rw [v];rfl) b e h hpm j k
           · exact ih w1 rem1 ws1 a0 m a2 b0 b1 b2 a b e (le_of_not_ge hpm) i j k
     · rw [h6,cond_true] at a;set m:=_D (J a0 b0) 2
       cases v:qx fuel w' rem' ws' a0 a1 a2 m b1 b2 with
       | fail=>rw [v] at a;cases a
       | ok w1 rem1 ws1=>
         rw [v] at a
         by_cases hpm:p 0<=(m:G)/SC
         · exact ih w' rem' ws' a0 a1 a2 m b1 b2 (by rw [v];rfl) b hpm h i j k
         · exact ih w1 rem1 ws1 m a1 a2 b0 b1 b2 a (le_of_not_ge hpm) e h i j k
   · rw [h3,cond_true] at a;set ev:=xu a0 a1 a2 b0 b1 b2
     cases x:_L ev jw
     · rw [x,cond_false] at a;cases a
     · have g5:=zq x;have g6:=qbl a0 a1 a2 b0 b1 b2 g7 g8 g9 k0 k1 p hp b e h i j k
       have h5:((jw:G)-98*(SC:G))/SC<=j6:=by
         dsimp [jw,SC,j6];norm_num
       have h4:((ev:G)-98*SC)/SC<=((jw:G)-98*SC)/SC:= _dl (by linarith [Nat.cast_le (α:=G).mpr g5]) (_lo q)
       exact _lt g6 (_lt h4 h5)
lemma qab (ws:List Nat) (e:jy ws 0 0 0 SC SC SC=true) : ∀ p:O->G,qf p->qbd qh qj z5 p<=j6:=by
 intro p hp;dsimp only [jy] at e;have a:(0:G)<(SC:G):=by dsimp [SC];positivity
 have b:∀ x:O,p x<=(SC:G)/SC:=fun x=> by
  rw [_ds (_ng a)];have h:=hp.2;rw [_f3] at h;have:=hp.1 0;have:=hp.1 1;have:=hp.1 2
  fin_cases x <;> dsimp <;> linarith
 exact qao 30 0 0 ws 0 0 0 SC SC SC e p hp (by simp [hp.1 0]) (b 0) (by simp [hp.1 1]) (b 1) (by simp [hp.1 2]) (b 2)
lemma w8 (a:Nat->Nat->Nat) (e:∀ x y:O,12<=a x.1 y.1) (h0:∀ x:O,a x.1 0+a x.1 1+a x.1 2=300) (o0 o1 o2 o3:O) (c0 c1 c2 c3 b0 b1 b2 b3:Nat) (y:O) (hc:c0+c1+c2+c3=SC) (p0 p1 p2 p3:G) (h6:0<=p0) (h7:0<=p1) (h8:0<=p2) (h9:0<=p3) :
  let qY:G:=p0*((a o0.1 y.1:G)/300)+p1*((a o1.1 y.1:G)/300) +
   p2*((a o2.1 y.1:G)/300)+p3*((a o3.1 y.1:G)/300)
  let b:=zd 1 ((c0*a o0.1 y.1+c1*a o1.1 y.1+c2*a o2.1 y.1+c3*a o3.1 y.1)/300)
  (1<=b/\b<=SC/\b=(c0*a o0.1 y.1+c1*a o1.1 y.1+c2*a o2.1 y.1+c3*a o3.1 y.1)/300)/\
  match ke a o0.1 o1.1 o2.1 o3.1 c0 c1 c2 c3 y.1 b0 b1 b2 b3 with
  | P4.mk g0 g1 g2 g3=>
   (1/2:G)*(qY*(-log ((b:G)/SC)))<= p0*(((g0:G)-b0)/SC)+p1*(((g1:G)-b1)/SC) +p2*(((g2:G)-b2)/SC)+p3*(((g3:G)-b3)/SC):=by
 intro qY b
 have q:(0:G)<(SC:G):=by dsimp [SC];positivity
 have h3:12*SC<=c0*a o0.1 y.1+c1*a o1.1 y.1+c2*a o2.1 y.1+c3*a o3.1 y.1:=by
  have:=e o0 y;have:=e o1 y;have:=e o2 y;have:=e o3 y;nlinarith
 have h4:c0*a o0.1 y.1+c1*a o1.1 y.1+c2*a o2.1 y.1+c3*a o3.1 y.1<=300*SC:=by
  have t:∀ x:O,a x.1 y.1<=300:=fun x=> by have:=h0 x;fin_cases y <;> dsimp <;> omega
  have:=t o0;have:=t o1;have:=t o2;have:=t o3;nlinarith
 have h5:1<=(c0*a o0.1 y.1+c1*a o1.1 y.1+c2*a o2.1 y.1+c3*a o3.1 y.1)/300:=by
  dsimp [SC] at *;omega
 have i:b=(c0*a o0.1 y.1+c1*a o1.1 y.1+c2*a o2.1 y.1+c3*a o3.1 y.1)/300:=by
  dsimp [b];rw [wy];omega
 have r:1<=b:=by omega
 have j:b<=SC:=by rw [i];omega
 refine ⟨⟨r,j,i⟩,?_⟩
 unfold ke
 have g4:=zr b r j
 have v:0<=qY:=by dsimp [qY];positivity
 have z:=_ml (_ml g4 v) (by norm_num:(0:G)<=1/2)
 have h:∀ k:Nat,(1/2:G)*(((k:G)/300)*((qd b:G)/SC))<= ((((qd b*k+599)/600:Nat):G))/SC:=by
  intro k
  have h1:=qq (qd b*k) 600 (by omega)
  rw [show qd b*k+600-1=qd b*k+599 by omega] at h1
  have h2:=_dl h1 (_lo q)
  push_cast at h2
  linarith [show (qd b:G)*k/600/SC=(1/2:G)*(((k:G)/300)*((qd b:G)/SC)) by ring]
 change (1/2:G)*(qY*(-log ((b:G)/SC)))<= p0*((((b0+(qd b*a o0.1 y.1+599)/600:Nat):G)-b0)/SC) +p1*((((b1+(qd b*a o1.1 y.1+599)/600:Nat):G)-b1)/SC) +p2*((((b2+(qd b*a o2.1 y.1+599)/600:Nat):G)-b2)/SC) +p3*((((b3+(qd b*a o3.1 y.1+599)/600:Nat):G)-b3)/SC)
 push_cast
 have g5:=_ml (h (a o0.1 y.1)) h6
 have g6:=_ml (h (a o1.1 y.1)) h7
 have g7:=_ml (h (a o2.1 y.1)) h8
 have g8:=_ml (h (a o3.1 y.1)) h9
 dsimp [qY] at z ⊢
 rw [show (((b0:G)+((qd b*a o0.1 y.1+599)/600:Nat))-b0)/SC=(((qd b*a o0.1 y.1+599)/600:Nat):G)/SC by ring,show (((b1:G)+((qd b*a o1.1 y.1+599)/600:Nat))-b1)/SC=(((qd b*a o1.1 y.1+599)/600:Nat):G)/SC by ring,show (((b2:G)+((qd b*a o2.1 y.1+599)/600:Nat))-b2)/SC=(((qd b*a o2.1 y.1+599)/600:Nat):G)/SC by ring,show (((b3:G)+((qd b*a o3.1 y.1+599)/600:Nat))-b3)/SC=(((qd b*a o3.1 y.1+599)/600:Nat):G)/SC by ring]
 linarith [show (1/2:G)*((p0*((a o0.1 y.1:G)/300)+p1*((a o1.1 y.1:G)/300) +p2*((a o2.1 y.1:G)/300)+p3*((a o3.1 y.1:G)/300))*((qd b:G)/SC)) = p0*((1/2:G)*(((a o0.1 y.1:G)/300)*((qd b:G)/SC))) +p1*((1/2:G)*(((a o1.1 y.1:G)/300)*((qd b:G)/SC))) +p2*((1/2:G)*(((a o2.1 y.1:G)/300)*((qd b:G)/SC))) +p3*((1/2:G)*(((a o3.1 y.1:G)/300)*((qd b:G)/SC))) by ring]
lemma qbm (ka kb la ha lb hb a b:Nat) (pa pb:G) (h4:(la:G)/SC<=pa) (h5:pa<=(ha:G)/SC) (h6:(lb:G)/SC<=pb) (h7:pb<=(hb:G)/SC) (h0:(a:G)/SC<=pa+pb) (h1:pa+pb<=(b:G)/SC) (h8:(zi:G)/SC<=pa+pb) (h9:ka<=300) (g0:kb<=300) (t:pa+pb<=1) :
  let v:G:=pa*((ka:G)/300)+pb*((kb:G)/300)
  match qaa ka kb la ha lb hb a b with
  | P2.mk s0 sl=>v*log v<=(((s0:G)-(Z1:G))/SC)+(((sl:G)-(Z1:G))/SC)*v:=by
 intro v
 have h2:=qa4 ka kb la ha lb hb a b pa pb h4 h5 h6 h7 h0 h1 h8 h9 g0 t
 dsimp only at h2
 set x:=cond (_L kb ka) (let e:=qy hb (_S a la);J (H ka (_S a e)) (H kb e))
  (let h:=qy ha (_S a lb);J (H kb (_S a h)) (H ka h))
 set y:=cond (_L kb ka) (let h:=qy ha (_S b lb);J (H ka h) (H kb (_S b h)))
  (let e:=qy hb (_S b la);J (H kb e) (H ka (_S b e)))
 set tl:=zd (_D x 300) (_D (H zi (qy ka kb)) 300)
 set th:=qy SC (zd tl (_D (J y 299) 300))
 obtain ⟨k,q,i,j⟩:=h2
 have z:((ka:G)/300)*pa+((kb:G)/300)*pb=v:=by dsimp [v];ring
 rw [z] at i j
 have r:=xd tl th k q
 have h3:qaa ka kb la ha lb hb a b=wv tl th:=rfl
 rw [h3]
 cases g1:wv tl th with
 | mk s0 sl=>
  dsimp only;rw [g1] at r
  exact r v i j
lemma xf (a:Nat->Nat->Nat) (e:∀ x:O,a x.1 0+a x.1 1+a x.1 2=300) (oa ob y:O) (la ha lb hb j q oi ola olb:Nat) (pa pb:G) (t:(la:G)/SC<=pa) (h9:pa<=(ha:G)/SC) (z:(lb:G)/SC<=pb) (g0:pb<=(hb:G)/SC) (h0:(j:G)/SC<=pa+pb) (h3:pa+pb<=(q:G)/SC) (g1:(zi:G)/SC<=pa+pb) (r:pa+pb<=1) :
  let v:G:=pa*((a oa.1 y.1:G)/300)+pb*((a ob.1 y.1:G)/300)
  match ja a oa.1 ob.1 la ha lb hb j q y.1 oi ola olb with
  | P3.mk g2 h4 h5=>
   v*log v<= (((g2:G)-oi-(Z1:G))/SC) +pa*(((h4:G)-ola-(Z1:G))/SC) +pb*(((h5:G)-olb-(Z1:G))/SC):=by
 intro v
 have h:(0:G)<(SC:G):=by dsimp [SC];positivity
 have g3:0<=pa:=_lt (by positivity) t
 have g4:0<=pb:=_lt (by positivity) z
 have h6:a oa.1 y.1<=300:=by have:=e oa;fin_cases y <;> dsimp <;> omega
 have h7:a ob.1 y.1<=300:=by have:=e ob;fin_cases y <;> dsimp <;> omega
 have b:=qbm (a oa.1 y.1) (a ob.1 y.1) la ha lb hb j q pa pb t h9 z g0 h0 h3 g1 h6 h7 r
 unfold ja;dsimp only
 cases g5:qaa (a oa.1 y.1) (a ob.1 y.1) la ha lb hb j q with
 | mk s0 sl=>
  dsimp only;rw [g5] at b
  have h8:=b
  have i:∀ k:Nat,k<=300-> (((sl:G)-(Z1:G))/SC)*((k:G)/300)<= ((((sl*k+(300-k)*Z1+299)/300:Nat):G)-(Z1:G))/SC:=by
   intro k hk
   have h1:=qq (sl*k+(300-k)*Z1) 300 (by omega)
   rw [show sl*k+(300-k)*Z1+300-1=sl*k+(300-k)*Z1+299 by omega] at h1
   have h2:=_dl h1 (_lo h)
   push_cast [Nat.cast_sub hk] at h2
   linarith [show ((sl:G)*k+(300-(k:G))*Z1)/300/SC-(Z1:G)/SC = (((sl:G)-Z1)/SC)*((k:G)/300) by ring,show ((((sl*k+(300-k)*Z1+299)/300:Nat):G)-Z1)/SC = (((sl*k+(300-k)*Z1+299)/300:Nat):G)/SC-(Z1:G)/SC by ring]
  have ca:=_ml (i (a oa.1 y.1) h6) g3
  have cb:=_ml (i (a ob.1 y.1) h7) g4
  change v*log v<= ((((oi+s0:Nat):G)-oi-Z1)/SC) +pa*((((ola+(sl*a oa.1 y.1+(300-a oa.1 y.1)*Z1+299)/300:Nat):G)-ola-Z1)/SC) +pb*((((olb+(sl*a ob.1 y.1+(300-a ob.1 y.1)*Z1+299)/300:Nat):G)-olb-Z1)/SC)
  push_cast
  dsimp [v] at h8 ⊢
  rw [show (((oi:G)+s0)-oi-Z1)/SC=((s0:G)-Z1)/SC by ring,show (((ola:G)+((sl*a oa.1 y.1+(300-a oa.1 y.1)*Z1+299)/300:Nat))-ola-Z1)/SC = ((((sl*a oa.1 y.1+(300-a oa.1 y.1)*Z1+299)/300:Nat):G)-Z1)/SC by ring,show (((olb:G)+((sl*a ob.1 y.1+(300-a ob.1 y.1)*Z1+299)/300:Nat))-olb-Z1)/SC = ((((sl*a ob.1 y.1+(300-a ob.1 y.1)*Z1+299)/300:Nat):G)-Z1)/SC by ring]
  linarith only [h8,ca,cb,show (((sl:G)-Z1)/SC)*(pa*((a oa.1 y.1:G)/300)+pb*((a ob.1 y.1:G)/300)) = pa*((((sl:G)-Z1)/SC)*((a oa.1 y.1:G)/300)) +pb*((((sl:G)-Z1)/SC)*((a ob.1 y.1:G)/300)) by ring]
lemma kr (a:Nat->Nat->Nat) (h:∀ x:O,a x.1 0+a x.1 1+a x.1 2=300) (oa ob:O) (la ha lb hb b e oi ola olb:Nat) (pa pb:G) (q:(la:G)/SC<=pa) (r:pa<=(ha:G)/SC) (t:(lb:G)/SC<=pb) (v:pb<=(hb:G)/SC) (j:(b:G)/SC<=pa+pb) (k:pa+pb<=(e:G)/SC) (z:(zi:G)/SC<=pa+pb) (i:pa+pb<=1) : match zx a oa.1 ob.1 la ha lb hb b e oi ola olb with
  | P3.mk h8 h6 h7=> ∑ y:O,(pa*((a oa.1 y.1:G)/300)+pb*((a ob.1 y.1:G)/300)) * log (pa*((a oa.1 y.1:G)/300)+pb*((a ob.1 y.1:G)/300))<= (((h8:G)-oi-3*(Z1:G))/SC) + pa*(((h6:G)-ola-3*(Z1:G))/SC) + pb*(((h7:G)-olb-3*(Z1:G))/SC):=by
 unfold zx
 have h3:=xf a h oa ob 0 la ha lb hb b e oi ola olb pa pb q r t v j k z i
 dsimp only [Fin.val_zero] at h3
 cases h0:ja a oa.1 ob.1 la ha lb hb b e 0 oi ola olb with
 | mk oi0 la0 lb0=>
  dsimp only;rw [h0] at h3
  have h4:=xf a h oa ob 1 la ha lb hb b e oi0 la0 lb0 pa pb q r t v j k z i
  dsimp only [Fin.val_one] at h4
  cases h1:ja a oa.1 ob.1 la ha lb hb b e 1 oi0 la0 lb0 with
  | mk oi1 la1 lb1=>
   dsimp only;rw [h1] at h4;have h5:=xf a h oa ob 2 la ha lb hb b e oi1 la1 lb1 pa pb q r t v j k z i;dsimp only [Fin.val_two] at h5
   cases h2:ja a oa.1 ob.1 la ha lb hb b e 2 oi1 la1 lb1 with
   | mk oi2 la2 lb2=>
    dsimp only;rw [h2] at h5;rw [_f3];dsimp only at h3 h4 h5;have:(((oi0:G)-oi-Z1)/SC)+(((oi1:G)-oi0-Z1)/SC)+(((oi2:G)-oi1-Z1)/SC) = ((oi2:G)-oi-3*Z1)/SC:=(by ring);have:pa*(((la0:G)-ola-Z1)/SC)+pa*(((la1:G)-la0-Z1)/SC)+pa*(((la2:G)-la1-Z1)/SC) = pa*(((la2:G)-ola-3*Z1)/SC):=(by ring);have:pb*(((lb0:G)-olb-Z1)/SC)+pb*(((lb1:G)-lb0-Z1)/SC)+pb*(((lb2:G)-lb1-Z1)/SC) = pb*(((lb2:G)-olb-3*Z1)/SC):=(by ring);dsimp only [Fin.val_zero,Fin.val_one,Fin.val_two];linarith
lemma qaw (S la ha lb hb:Nat) (hS:0<S) (pa pb:G) (h3:(la:G)/S<=pa) (h7:pa<=(ha:G)/S) (h4:(lb:G)/S<=pb) (h8:pb<=(hb:G)/S) (hq:0<pa+pb) :
  let r:=let d:=J la hb;cond (_E d 0) 0 (_D (H la S) d)
  let j:=let d:=J ha lb;cond (_E d 0) S (qy S (_D (_S (J (H ha S) d) 1) d))
  r<=j/\j<=S/\(r:G)/S<=pa/(pa+pb)/\pa/(pa+pb)<=(j:G)/S:=by
 intro r j
 have a:(0:G)<(S:G):=Nat.cast_pos.mpr hS
 have h5:0<=pa:=_lt (by positivity) h3
 have h9:0<=pb:=_lt (by positivity) h4
 have q:pa/(pa+pb)<=1:=(div_le_one hq).mpr (by linarith)
 have h1:(r:G)/S<=pa/(pa+pb):=by
  dsimp [r]
  cases y:_E (J la hb) 0
  · simp only [cond_false]
    have h:0<la+hb:=by
      by_contra hc;have:la+hb=0:=by omega
      have:_E (J la hb) 0=true:=(by change _E (la+hb) 0=true;rw [this];rfl);rw [this] at y;cases y
    have v:=q0 (la*S) (la+hb) h;have e:=_dl v (_lo a);push_cast at e;rw [show (la:G)*(S:G)/((la:G)+hb)/S=(la:G)/((la:G)+hb) by field_simp [_ng a]] at e
    have k:(la:G)/((la:G)+hb)<=pa/(pa+pb):=by
      have i:(0:G)<(la:G)+hb:=(by exact_mod_cast h);rw [div_le_div_iff₀ i hq]
      have h0:(la:G)*pb<=pa*(hb:G):=by
       have:((la:G)/S)*pb<=pa*((hb:G)/S):=mul_le_mul h3 h8 h9 h5;have:=_mr this (_lo a);linarith [show ((la:G)/S)*pb*S=(la:G)*pb by field_simp [_ng a],show pa*((hb:G)/S)*S=pa*(hb:G) by field_simp [_ng a]]
      linarith
    exact _lt e k
  · simp only [cond_true,Nat.cast_zero,zero_div];exact _dn h5 (_lo hq)
 have h2:pa/(pa+pb)<=(j:G)/S:=by
  dsimp [j]
  cases y:_E (J ha lb) 0
  · simp only [cond_false,zu,Nat.cast_min,wa _ _ (_lo a),_ds (_ng a)];apply le_min q
    have h:0<ha+lb:=by
      by_contra hc;have:ha+lb=0:=by omega
      have:_E (J ha lb) 0=true:=(by change _E (ha+lb) 0=true;rw [this];rfl);rw [this] at y;cases y
    have v:=qq (ha*S) (ha+lb) h;have e:=_dl v (_lo a);push_cast at e;rw [show (ha:G)*(S:G)/((ha:G)+lb)/S=(ha:G)/((ha:G)+lb) by field_simp [_ng a]] at e
    have k:pa/(pa+pb)<=(ha:G)/((ha:G)+lb):=by
      have i:(0:G)<(ha:G)+lb:=(by exact_mod_cast h);rw [div_le_div_iff₀ hq i]
      have h0:pa*(lb:G)<=(ha:G)*pb:=by
       have:pa*((lb:G)/S)<=((ha:G)/S)*pb:=mul_le_mul h7 h4 (by positivity) (by positivity)
       have:=_mr this (_lo a);linarith [show pa*((lb:G)/S)*S=pa*(lb:G) by field_simp [_ng a],show ((ha:G)/S)*pb*S=(ha:G)*pb by field_simp [_ng a]]
      linarith
    exact _lt k e
  · simp only [cond_true,_ds (_ng a)];exact q
 have t:r<=j:=Nat.cast_le.mp ((div_le_div_iff_of_pos_right a).mp (_lt h1 h2))
 have z:j<=S:=by
  have h6:∀ (b:Bool) (x:Nat),cond b S (qy S x)<=S:=fun b x=> by
    cases b
    · rw [cond_false,zu];exact min_le_left _ _
    · exact le_rfl
  exact h6 _ _
 exact ⟨t,z,h1,h2⟩
lemma jl (la ha lb hb:Nat) (pa pb:G) (hla:(la:G)/SC<=pa) (hha:pa<=(ha:G)/SC) (hlb:(lb:G)/SC<=pb) (hhb:pb<=(hb:G)/SC) (hq:0<pa+pb) :
  let rLo:=let d:=J la hb;cond (_E d 0) 0 (_D (H la SC) d)
  let rHi:=let d:=J ha lb;cond (_E d 0) SC (qy SC (_D (_S (J (H ha SC) d) 1) d))
  rLo<=rHi/\rHi<=SC/\(rLo:G)/SC<=pa/(pa+pb)/\pa/(pa+pb)<=(rHi:G)/SC:=
 qaw SC la ha lb hb (by dsimp [SC];omega) pa pb hla hha hlb hhb hq
lemma qar (o0 o1 o2 o3:O) (p:I×I->G) :
  let p0:=p (0,0);let p1:=p (0,1);let p2:=p (1,0);let p3:=p (1,1)
  let f:=ku o0 o1 o2 o3
  let qY:O->G:=fun y=>p0*qh o0 y+p1*qh o1 y+p2*qh o2 y+p3*qh o3 y
  let qZ:O->G:=fun z=>p0*qj o0 z+p1*qj o1 z+p2*qj o2 z+p3*qj o3 z
  qo qh qj z5 (q4 p f) = (1/2:G)*o qY+(1/2:G)*o qZ +(-(p0*log p0+p1*log p1+p2*log p2+p3*log p3)) +(∑ y:O,(p0*qh o0 y+p1*qh o1 y)*log (p0*qh o0 y+p1*qh o1 y)) +(∑ y:O,(p2*qh o2 y+p3*qh o3 y)*log (p2*qh o2 y+p3*qh o3 y)) +(∑ z:O,(p0*qj o0 z+p2*qj o2 z)*log (p0*qj o0 z+p2*qj o2 z)) +(∑ z:O,(p1*qj o1 z+p3*qj o3 z)*log (p1*qj o1 z+p3*qj o3 z)) +(p0*z5 o0+p1*z5 o1+p2*z5 o2+p3*z5 o3):=by
 intro p0 p1 p2 p3 f qY qZ
 have i:push (fun t:I×I×O=>(t.1,t.2.1)) (q4 p f)=p:=by
  funext ⟨u,v⟩;dsimp [push,q4];rw [_sp,_ss u]
  · rw [_sp,_ss v]
    · rw [_ss (f (u,v))]
      · simp
      · intro x _ hx;simp [Ne.symm hx]
      · exact _nu
    · intro v' _ hv';refine _sz (fun x _=> by simp [hv'])
    · exact _nu
  · intro u' _ hu';refine _sz (fun vx _=> by simp [hu'])
  · exact _nu
 have a:∀ g:O->G,∑ x:O,push (fun t:I×I×O=>t.2.2) (q4 p f) x*g x = p0*g o0+p1*g o1+p2*g o2+p3*g o3:=by
  intro g
  calc
    (∑ x:O,push (fun t:I×I×O=>t.2.2) (q4 p f) x*g x) = ∑ x:O,∑ t:I×I×O,(if t.2.2=x then q4 p f t*g x else 0):=by
        refine _sr (fun x _=>?_)
        dsimp [push];rw [_sm];refine _sr (fun t _=> by split_ifs <;> ring)
    _ = ∑ t:I×I×O,q4 p f t*g t.2.2:=by
        rw [_cm];refine _sr (fun t _=>?_)
        rw [_ss t.2.2]
        · simp
        · intro x _ hx;simp [Ne.symm hx]
        · exact _nu
    _ = ∑ u:I,∑ v:I,p (u,v)*g (f (u,v)):=by
        simp_rw [_sp]
        refine _sr (fun u _=>_sr (fun v _=>?_))
        rw [_ss (f (u,v))]
        · dsimp [q4];simp
        · intro x _ hx;dsimp [q4];simp [Ne.symm hx]
        · exact _nu
    _ = p0*g o0+p1*g o1+p2*g o2+p3*g o3:=by
        rw [_f2,_f2,_f2];dsimp [p0,p1,p2,p3,f,ku];ring
 have b:qb qh (push (fun t:I×I×O=>t.2.2) (q4 p f))=qY:=by
  funext y;exact a (fun x=>qh x y)
 have e:qb qj (push (fun t:I×I×O=>t.2.2) (q4 p f))=qZ:=by
  funext z;exact a (fun x=>qj x z)
 have j:∀ u y,qc qh (push (fun t:I×I×O=>(t.1,t.2.2)) (q4 p f)) (u,y) = ∑ v:I,p (u,v)*qh (f (u,v)) y:=by
  intro u y;dsimp [qc,push]
  simp_rw [_sm];rw [_cm]
  calc _ = ∑ t:I×I×O,(if t.1=u then q4 p f t*qh t.2.2 y else 0):=by
        refine _sr (fun t _=>?_)
        by_cases hu:t.1=u
        · rw [if_pos hu,_ss t.2.2]
          · simp [hu]
          · intro x _ hx;have:(t.1,t.2.2)≠(u,x):=fun h=>hx (Prod.mk.inj h).2.symm;simp [this]
          · exact _nu
        · rw [if_neg hu];refine _sz (fun x _=>?_)
          have:(t.1,t.2.2)≠(u,x):=fun h=>hu (Prod.mk.inj h).1;simp [this]
    _ = ∑ v:I,p (u,v)*qh (f (u,v)) y:=by
        rw [_sp,_ss u]
        · rw [_sp]
          refine _sr (fun v _=>?_)
          rw [_ss (f (u,v))]
          · dsimp [q4];simp
          · intro x _ hx;dsimp [q4];simp [Ne.symm hx]
          · exact _nu
        · intro u' _ hu';refine _sz (fun vx _=> by simp [hu'])
        · exact _nu
 have k:∀ v z,qc qj (push (fun t:I×I×O=>(t.2.1,t.2.2)) (q4 p f)) (v,z) = ∑ u:I,p (u,v)*qj (f (u,v)) z:=by
  intro v z;dsimp [qc,push]
  simp_rw [_sm];rw [_cm]
  calc _ = ∑ t:I×I×O,(if t.2.1=v then q4 p f t*qj t.2.2 z else 0):=by
        refine _sr (fun t _=>?_)
        by_cases hv:t.2.1=v
        · rw [if_pos hv,_ss t.2.2]
          · simp [hv]
          · intro x _ hx;have:(t.2.1,t.2.2)≠(v,x):=fun h=>hx (Prod.mk.inj h).2.symm;simp [this]
          · exact _nu
        · rw [if_neg hv];refine _sz (fun x _=>?_)
          have:(t.2.1,t.2.2)≠(v,x):=fun h=>hv (Prod.mk.inj h).1;simp [this]
    _ = ∑ u:I,p (u,v)*qj (f (u,v)) z:=by
        rw [_sp]
        refine _sr (fun u _=>?_)
        rw [_sp,_ss v]
        · rw [_ss (f (u,v))]
          · dsimp [q4];simp
          · intro x _ hx;dsimp [q4];simp [Ne.symm hx]
          · exact _nu
        · intro v' _ hv';refine _sz (fun x _=> by simp [hv'])
        · exact _nu
 dsimp [qo]
 rw [i,b,e,a z5]
 have q:o p=-(p0*log p0+p1*log p1+p2*log p2+p3*log p3):=by
  dsimp [o,negMulLog];rw [_sp,_f2,_f2,_f2];ring
 have r:-o (qc qh (push (fun t:I×I×O=>(t.1,t.2.2)) (q4 p f))) = (∑ y:O,(p0*qh o0 y+p1*qh o1 y)*log (p0*qh o0 y+p1*qh o1 y)) +(∑ y:O,(p2*qh o2 y+p3*qh o3 y)*log (p2*qh o2 y+p3*qh o3 y)):=by
  dsimp [o,negMulLog];rw [_sp,_f2]
  simp_rw [j,_f2,neg_mul,_sng];dsimp [p0,p1,p2,p3,f,ku];ring
 have h0:-o (qc qj (push (fun t:I×I×O=>(t.2.1,t.2.2)) (q4 p f))) = (∑ z:O,(p0*qj o0 z+p2*qj o2 z)*log (p0*qj o0 z+p2*qj o2 z)) +(∑ z:O,(p1*qj o1 z+p3*qj o3 z)*log (p1*qj o1 z+p3*qj o3 z)):=by
  dsimp [o,negMulLog];rw [_sp,_f2]
  simp_rw [k,_f2,neg_mul,_sng];dsimp [p0,p1,p2,p3,f,ku];ring
 linarith
lemma qdg (S la lb hc hd:Nat) (hS:0<S) (pa pb pc pd:G) (h:pa+pb+pc+pd=1) (b:(la:G)/S<=pa) (e:(lb:G)/S<=pb) (i:pc<=(hc:G)/S) (j:pd<=(hd:G)/S) : ((zd (J la lb) (_S S (J hc hd)):Nat):G)/S<=pa+pb:=by
 have a:(0:G)<(S:G):=Nat.cast_pos.mpr hS
 change ((zd (la+lb) (S-(hc+hd)):Nat):G)/S<=pa+pb
 rw [wy,Nat.cast_max,kd _ _ (_lo a)];apply max_le
 · push_cast;linarith [show ((la:G)+lb)/S=(la:G)/S+(lb:G)/S by ring]
 · by_cases hle:hc+hd<=S
   · rw [Nat.cast_sub hle];push_cast;have:(S:G)/S=1:=_ds (_ng a);linarith [show ((S:G)-((hc:G)+hd))/S=(S:G)/S-(hc:G)/S-(hd:G)/S by ring]
   · rw [Nat.sub_eq_zero_of_le (by omega)];push_cast;rw [zero_div]
     linarith [_lt (by positivity) b,_lt (by positivity) e]
lemma vb (la lb hc hd:Nat) (pa pb pc pd:G) (hsp:pa+pb+pc+pd=1) (hla:(la:G)/SC<=pa) (hlb:(lb:G)/SC<=pb) (hhc:pc<=(hc:G)/SC) (hhd:pd<=(hd:G)/SC) : ((zd (J la lb) (_S SC (J hc hd)):Nat):G)/SC<=pa+pb:= qdg SC la lb hc hd (by dsimp [SC];omega) pa pb pc pd hsp hla hlb hhc hhd
lemma qdh (S ha hb lc ld:Nat) (hS:0<S) (pa pb pc pd:G) (e:pa+pb+pc+pd=1) (h:pa<=(ha:G)/S) (i:pb<=(hb:G)/S) (j:(lc:G)/S<=pc) (k:(ld:G)/S<=pd) (b:lc+ld<=S) : pa+pb<=((qy (J ha hb) (_S S (J lc ld)):Nat):G)/S:=by
 have a:(0:G)<(S:G):=Nat.cast_pos.mpr hS
 change pa+pb<=((qy (ha+hb) (S-(lc+ld)):Nat):G)/S
 rw [zu,Nat.cast_min,wa _ _ (_lo a)];apply le_min
 · push_cast;linarith [show ((ha:G)+hb)/S=(ha:G)/S+(hb:G)/S by ring]
 · rw [Nat.cast_sub b];push_cast;have:(S:G)/S=1:=_ds (_ng a);linarith [show ((S:G)-((lc:G)+ld))/S=(S:G)/S-(lc:G)/S-(ld:G)/S by ring]
lemma vc (ha hb lc ld:Nat) (pa pb pc pd:G) (hsp:pa+pb+pc+pd=1) (hha:pa<=(ha:G)/SC) (hhb:pb<=(hb:G)/SC) (hlc:(lc:G)/SC<=pc) (hld:(ld:G)/SC<=pd) (hle:lc+ld<=SC) : pa+pb<=((qy (J ha hb) (_S SC (J lc ld)):Nat):G)/SC:= qdh SC ha hb lc ld (by dsimp [SC];omega) pa pb pc pd hsp hha hhb hlc hld hle
lemma jm (x:Nat) :
   let rt:=zd 1 (qy 4294967295 x)
   1<=rt/\rt<=SC/\1<=_S SC rt/\_S SC rt<=SC/\
   0<(rt:G)/SC/\(rt:G)/SC<1/\
   1-(rt:G)/SC=((_S SC rt:Nat):G)/SC:=by
 intro rt
 have h:∀ a b:Nat,_S a b=a-b:=fun _ _=>rfl
 rw [h]
 have e:(0:G)<(SC:G):=by dsimp [SC];positivity
 have i:1<=rt:=by dsimp [rt];rw [wy];omega
 have j:rt<=SC-1:=by dsimp [rt,SC];rw [wy,zu];omega
 refine ⟨i,by dsimp [SC] at *;omega,by dsimp [SC] at *;omega,Nat.sub_le SC rt,_dp (Nat.cast_pos.mpr (by omega)) e,?_,?_⟩
 · rw [div_lt_one e];exact Nat.cast_lt.mpr (by dsimp [SC] at *;omega)
 · rw [Nat.cast_sub (by dsimp [SC] at *;omega)];field_simp [_ng e]
lemma qa7 (e:Nat->Nat->Nat) (i:∀ x:O,e x.1 0+e x.1 1+e x.1 2=300) (q:∀ x y:O,12<=e x.1 y.1) (o0 o1 o2 o3:O) (c0 c1 c2 c3:Nat) (h8:c0+c1+c2+c3=SC) (p0 p1 p2 p3:G) (g0:0<=p0) (g1:0<=p1) (g2:0<=p2) (g3:0<=p3) (h1:p0+p1+p2+p3=1) :
  let qK:O->G:=fun y=>p0*((e o0.1 y.1:G)/300)+p1*((e o1.1 y.1:G)/300) +
   p2*((e o2.1 y.1:G)/300)+p3*((e o3.1 y.1:G)/300)
  let cK:O->G:=fun y=>((zd 1 ((c0*e o0.1 y.1+c1*e o1.1 y.1+c2*e o2.1 y.1+c3*e o3.1 y.1)/300):Nat):G)/SC
  (1/2:G)*o qK<=(1/2:G)*(qK 0*(-log (cK 0))) +(1/2:G)*(qK 1*(-log (cK 1)))+(1/2:G)*(qK 2*(-log (cK 2))):=by
 intro qK cK
 have j:(0:G)<(SC:G):=by dsimp [SC];positivity
 have v:qf qK:=by
  refine ⟨fun y=> by dsimp [qK];positivity,?_⟩
  rw [_f3];dsimp [qK]
  have s0:((e o0.1 0:G)+e o0.1 1+e o0.1 2)/300=1:=by
   have h:((e o0.1 0+e o0.1 1+e o0.1 2:Nat):G)=300:=(by exact_mod_cast i o0);push_cast at h;linarith
  have s1:((e o1.1 0:G)+e o1.1 1+e o1.1 2)/300=1:=by
   have h:((e o1.1 0+e o1.1 1+e o1.1 2:Nat):G)=300:=(by exact_mod_cast i o1);push_cast at h;linarith
  have s2:((e o2.1 0:G)+e o2.1 1+e o2.1 2)/300=1:=by
   have h:((e o2.1 0+e o2.1 1+e o2.1 2:Nat):G)=300:=(by exact_mod_cast i o2);push_cast at h;linarith
  have s3:((e o3.1 0:G)+e o3.1 1+e o3.1 2)/300=1:=by
   have h:((e o3.1 0+e o3.1 1+e o3.1 2:Nat):G)=300:=(by exact_mod_cast i o3);push_cast at h;linarith
  have hr:p0*((e o0.1 0:G)/300)+p1*((e o1.1 0:G)/300) +p2*((e o2.1 0:G)/300)+p3*((e o3.1 0:G)/300) +(p0*((e o0.1 1:G)/300)+p1*((e o1.1 1:G)/300) +p2*((e o2.1 1:G)/300)+p3*((e o3.1 1:G)/300)) +(p0*((e o0.1 2:G)/300)+p1*((e o1.1 2:G)/300) +p2*((e o2.1 2:G)/300)+p3*((e o3.1 2:G)/300)) = p0*(((e o0.1 0:G)+e o0.1 1+e o0.1 2)/300) +p1*(((e o1.1 0:G)+e o1.1 1+e o1.1 2)/300) +p2*(((e o2.1 0:G)+e o2.1 1+e o2.1 2)/300) +p3*(((e o3.1 0:G)+e o3.1 1+e o3.1 2)/300):=by ring
  rw [hr,s0,s1,s2,s3];linarith only [h1]
 have z:∀ y:O,0<cK y:=fun y=> by
  dsimp [cK];apply _dp _ j;rw [wy];exact Nat.cast_pos.mpr (by omega)
 have h0:∑ y:O,cK y<=1:=by
  have t:∀ y:O,1<=(c0*e o0.1 y.1+c1*e o1.1 y.1+c2*e o2.1 y.1+c3*e o3.1 y.1)/300:=fun y=> by
   have h9:12*SC<=c0*e o0.1 y.1+c1*e o1.1 y.1+c2*e o2.1 y.1+c3*e o3.1 y.1:=
    calc 12*SC=c0*12+c1*12+c2*12+c3*12:=by omega
     _<=c0*e o0.1 y.1+c1*e o1.1 y.1+c2*e o2.1 y.1+c3*e o3.1 y.1:=by
      gcongr;exacts [q o0 y,q o1 y,q o2 y,q o3 y]
   dsimp [SC] at h9;omega
  have k:∀ y:O,zd 1 ((c0*e o0.1 y.1+c1*e o1.1 y.1+c2*e o2.1 y.1+c3*e o3.1 y.1)/300) = (c0*e o0.1 y.1+c1*e o1.1 y.1+c2*e o2.1 y.1+c3*e o3.1 y.1)/300:=fun y=> by
   rw [wy];have:=t y;omega
  rw [_f3];dsimp [cK]
  have h4:=k 0;have h5:=k 1;have h6:=k 2
  dsimp only [Fin.val_zero,Fin.val_one,Fin.val_two] at h4 h5 h6
  rw [h4,h5,h6]
  have r:(c0*e o0.1 0+c1*e o1.1 0+c2*e o2.1 0+c3*e o3.1 0)/300 +(c0*e o0.1 1+c1*e o1.1 1+c2*e o2.1 1+c3*e o3.1 1)/300 +(c0*e o0.1 2+c1*e o1.1 2+c2*e o2.1 2+c3*e o3.1 2)/300<=SC:=by
   have h2:∀ a b c:Nat,a/300+b/300+c/300<=(a+b+c)/300:=fun a b c=> by omega
   have s0:=i o0;have s1:=i o1;have s2:=i o2;have s3:=i o3
   have h7:(c0*e o0.1 0+c1*e o1.1 0+c2*e o2.1 0+c3*e o3.1 0) +(c0*e o0.1 1+c1*e o1.1 1+c2*e o2.1 1+c3*e o3.1 1) +(c0*e o0.1 2+c1*e o1.1 2+c2*e o2.1 2+c3*e o3.1 2)=300*SC:=by
    calc _ = c0*(e o0.1 0+e o0.1 1+e o0.1 2) +c1*(e o1.1 0+e o1.1 1+e o1.1 2) +c2*(e o2.1 0+e o2.1 1+e o2.1 2) +c3*(e o3.1 0+e o3.1 1+e o3.1 2):=by ring
     _ = c0*300+c1*300+c2*300+c3*300:=by rw [s0,s1,s2,s3]
     _ = 300*SC:=by omega
   calc _<=_:=h2 _ _ _
    _ = (300*SC)/300:=by rw [h7]
    _ = SC:=by omega
  have h3:=_dl (Nat.cast_le (α:=G).mpr r) (_lo j)
  push_cast at h3;rw [_ds (_ng j)] at h3
  linarith only [h3,show ((((c0*e o0.1 0+c1*e o1.1 0+c2*e o2.1 0+c3*e o3.1 0)/300:Nat):G) +(((c0*e o0.1 1+c1*e o1.1 1+c2*e o2.1 1+c3*e o3.1 1)/300:Nat):G) +(((c0*e o0.1 2+c1*e o1.1 2+c2*e o2.1 2+c3*e o3.1 2)/300:Nat):G))/SC = (((c0*e o0.1 0+c1*e o1.1 0+c2*e o2.1 0+c3*e o3.1 0)/300:Nat):G)/SC +(((c0*e o0.1 1+c1*e o1.1 1+c2*e o2.1 1+c3*e o3.1 1)/300:Nat):G)/SC +(((c0*e o0.1 2+c1*e o1.1 2+c2*e o2.1 2+c3*e o3.1 2)/300:Nat):G)/SC by ring]
 have h:=_ml (vp v z h0) (by norm_num:(0:G)<=1/2)
 rw [_f3,mul_add,mul_add] at h;exact h
lemma xi (h v0 v1 v2 v3 l0 l1 l2 l3 h0 h1 h2 h3:Nat) (p0 p1 p2 p3:G) (i:p0+p1+p2+p3=1) (k:(l0:G)/SC<=p0) (q:p0<=(h0:G)/SC) (r:(l1:G)/SC<=p1) (t:p1<=(h1:G)/SC) (v:(l2:G)/SC<=p2) (x:p2<=(h2:G)/SC) (y:(l3:G)/SC<=p3) (z:p3<=(h3:G)/SC) : ((h:G)-6*(Z1:G))/SC + p0*(((v0:G)-((Z0:G)+9*Z1))/SC) + p1*(((v1:G)-((Z0:G)+9*Z1))/SC) + p2*(((v2:G)-((Z0:G)+9*Z1))/SC) + p3*(((v3:G)-((Z0:G)+9*Z1))/SC)<= ((J h (jx v0 v1 v2 v3 l0 l1 l2 l3 h0 h1 h2 h3):G)-482*(SC:G))/SC:=by
 have e:(0:G)<(SC:G):=(by dsimp [SC];positivity);have h6:(Z0:G)=2*(SC:G):=(by dsimp [Z0,SC];norm_num);have h7:(Z1:G)=32*(SC:G):=(by dsimp [Z1,SC];norm_num);have h8:=qb3 v0 v1 v2 v3 l0 l1 l2 l3 h0 h1 h2 h3 p0 p1 p2 p3 i k q r t v x y z
 have j:∀ a b:Nat,J a b=a+b:=fun _ _=>rfl;rw [j];set m4:=jx v0 v1 v2 v3 l0 l1 l2 l3 h0 h1 h2 h3
 have h4:(((h+m4:Nat):G)-482*SC)/SC=(h:G)/SC+(m4:G)/SC-482:=by
  push_cast;field_simp [_ng e]
 rw [h4]
 have h5:(6*(Z1:G))/SC+(p0+p1+p2+p3)*(((Z0:G)+9*Z1)/SC)=482:=by
  rw [i,_om,h6,h7];field_simp [_ng e];norm_num
 linarith only [h8,h5,show ((h:G)-6*(Z1:G))/SC +p0*(((v0:G)-((Z0:G)+9*Z1))/SC) +p1*(((v1:G)-((Z0:G)+9*Z1))/SC) +p2*(((v2:G)-((Z0:G)+9*Z1))/SC) +p3*(((v3:G)-((Z0:G)+9*Z1))/SC) = (h:G)/SC+((v0:G)/SC)*p0+((v1:G)/SC)*p1+((v2:G)/SC)*p2+((v3:G)/SC)*p3 -((6*(Z1:G))/SC+(p0+p1+p2+p3)*(((Z0:G)+9*Z1)/SC)) by ring]
lemma qbn (o0 o1 o2 o3:O) (l0 l1 l2 l3 h0 h1 h2 h3 b0 b1 b2 b3 q r t v j h k i:Nat) (p0 p1 p2 p3:G) (u5:0<=p0) (u6:0<=p1) (u7:0<=p2) (u8:0<=p3) (h9:p0+p1+p2+p3=1) (a2:(l0:G)/SC<=p0) (a3:p0<=(h0:G)/SC) (a4:(l1:G)/SC<=p1) (a5:p1<=(h1:G)/SC) (a6:(l2:G)/SC<=p2) (a7:p2<=(h2:G)/SC) (a8:(l3:G)/SC<=p3) (a9:p3<=(h3:G)/SC) (u9:(q:G)/SC<=p0+p2) (v0:p0+p2<=(r:G)/SC) (v1:(t:G)/SC<=p1+p3) (v2:p1+p3<=(v:G)/SC) (b7:(zi:G)/SC<=p0+p2) (b8:(zi:G)/SC<=p1+p3) (b9:0<p0+p1) (c0:0<p2+p3) (g8:j<=h) (g9:h<=SC) (v3:(j:G)/SC<=p0/(p0+p1)) (e0:p0/(p0+p1)<=(h:G)/SC) (k0:k<=i) (k1:i<=SC) (e1:(k:G)/SC<=p2/(p2+p3)) (e2:p2/(p2+p3)<=(i:G)/SC) (k2:(1/2:G)*o (fun y=>p0*qh o0 y+p1*qh o1 y+p2*qh o2 y+p3*qh o3 y) + (1/2:G)*o (fun z=>p0*qj o0 z+p1*qj o1 z+p2*qj o2 z+p3*qj o3 z) + (p0*z5 o0+p1*z5 o1+p2*z5 o2+p3*z5 o3)<= p0*(((b0:G)-Z0)/SC)+p1*(((b1:G)-Z0)/SC) + p2*(((b2:G)-Z0)/SC)+p3*(((b3:G)-Z0)/SC)) : (1/2:G)*o (fun y=>p0*qh o0 y+p1*qh o1 y+p2*qh o2 y+p3*qh o3 y) + (1/2:G)*o (fun z=>p0*qj o0 z+p1*qj o1 z+p2*qj o2 z+p3*qj o3 z) + (-(p0*log p0+p1*log p1+p2*log p2+p3*log p3)) + (∑ y:O,(p0*qh o0 y+p1*qh o1 y)*log (p0*qh o0 y+p1*qh o1 y)) + (∑ y:O,(p2*qh o2 y+p3*qh o3 y)*log (p2*qh o2 y+p3*qh o3 y)) + (∑ z:O,(p0*qj o0 z+p2*qj o2 z)*log (p0*qj o0 z+p2*qj o2 z)) + (∑ z:O,(p1*qj o1 z+p3*qj o3 z)*log (p1*qj o1 z+p3*qj o3 z)) + (p0*z5 o0+p1*z5 o1+p2*z5 o2+p3*z5 o3)<= (((match zx zz o0.1 o2.1 l0 h0 l2 h2 q r 0 b0 b2 with
   | P3.mk oi ol0 ol2=> match zx zz o1.1 o3.1 l1 h1 l3 h3 t v oi b1 b3 with
   | P3.mk oi ol1 ol3=> match wb q5 o0.1 o1.1 j h with
   | P2.mk ga01 gb01=>
   let rt01:=zd 1 (qy 4294967295 (zd j (qy h (q3 (J ga01 ol0) (J gb01 ol1)))))
   match wb q5 o2.1 o3.1 k i with
   | P2.mk ga23 gb23=>
   let rt23:=zd 1 (qy 4294967295 (zd k (qy i (q3 (J ga23 ol2) (J gb23 ol3)))))
   J oi (jx (J (J ol0 (qd rt01)) ga01) (J (J ol1 (qd (_S SC rt01))) gb01) (J (J ol2 (qd rt23)) ga23) (J (J ol3 (qd (_S SC rt23))) gb23) l0 l1 l2 l3 h0 h1 h2 h3):Nat):G)-482*(SC:G))/SC:=by
 have e:∀ a b:Nat,J a b=a+b:=fun _ _=>rfl
 have x:=kr zz xl o0 o2 l0 h0 l2 h2 q r 0 b0 b2 p0 p2 a2 a3 a6 a7 u9 v0 b7 (by linarith only [h9,u6,u8])
 cases c1:zx zz o0.1 o2.1 l0 h0 l2 h2 q r 0 b0 b2 with
 | mk oi1 ol0 ol2=>
  dsimp only;rw [c1] at x
  have h4:=kr zz xl o1 o3 l1 h1 l3 h3 t v oi1 b1 b3 p1 p3 a4 a5 a8 a9 v1 v2 b8 (by linarith only [h9,u5,u7])
  cases c2:zx zz o1.1 o3.1 l1 h1 l3 h3 t v oi1 b1 b3 with
  | mk oi2 ol1 ol3=>
   dsimp only;rw [c2] at h4
   have k3:=k4 q5 qb8 w4 o0 o1 j h g8 g9 p0 p1 u5 u6 b9 v3 e0
   cases b5:wb q5 o0.1 o1.1 j h with
   | mk ga01 gb01=>
    dsimp only;rw [b5] at k3;have u0:=k4 q5 qb8 w4 o2 o3 k i k0 k1 p2 p3 u7 u8 c0 e1 e2
    cases b6:wb q5 o2.1 o3.1 k i with
    | mk ga23 gb23=>
     dsimp only;rw [b6] at u0;generalize zd j (qy h (q3 (J ga01 ol0) (J gb01 ol1)))=x01;generalize zd k (qy i (q3 (J ga23 ol2) (J gb23 ol3)))=x23;obtain ⟨u1,g2,g3,h5,u2,g4,h6⟩:=jm x01;obtain ⟨u3,g5,g6,h7,u4,g7,h8⟩:=jm x23;generalize zd 1 (qy 4294967295 x01)=rt01 at u1 g2 g3 h5 u2 g4 h6 ⊢;generalize zd 1 (qy 4294967295 x23)=rt23 at u3 g5 g6 h7 u4 g7 h8 ⊢;have g0:=kf u5 u6 u2 g4;have g1:=kf u7 u8 u4 g7;rw [h6] at g0;rw [h8] at g1;have e3:=_ml (zr rt01 u1 g2) u5;have e4:=_ml (zr (_S SC rt01) g3 h5) u6;have e5:=_ml (zr rt23 u3 g5) u7;have e6:=_ml (zr (_S SC rt23) g6 h7) u8;have b4:=xi oi2 (J (J ol0 (qd rt01)) ga01) (J (J ol1 (qd (_S SC rt01))) gb01) (J (J ol2 (qd rt23)) ga23) (J (J ol3 (qd (_S SC rt23))) gb23) l0 l1 l2 l3 h0 h1 h2 h3 p0 p1 p2 p3 h9 a2 a3 a4 a5 a6 a7 a8 a9;have e7:(((oi1:G)-(0:Nat)-3*Z1)/SC)+(((oi2:G)-oi1-3*Z1)/SC)=((oi2:G)-6*Z1)/SC:=(by push_cast;ring);have e8:p0*(((b0:G)-Z0)/SC)+p0*(((ol0:G)-b0-3*Z1)/SC)+p0*((qd rt01:G)/SC)+p0*(((ga01:G)-6*Z1)/SC) = p0*((((J (J ol0 (qd rt01)) ga01:Nat):G)-(Z0+9*Z1))/SC):=(by rw [e,e];push_cast;ring);have e9:p1*(((b1:G)-Z0)/SC)+p1*(((ol1:G)-b1-3*Z1)/SC)+p1*((qd (_S SC rt01):G)/SC)+p1*(((gb01:G)-6*Z1)/SC) = p1*((((J (J ol1 (qd (_S SC rt01))) gb01:Nat):G)-(Z0+9*Z1))/SC):=(by rw [e,e];push_cast;ring);have a0:p2*(((b2:G)-Z0)/SC)+p2*(((ol2:G)-b2-3*Z1)/SC)+p2*((qd rt23:G)/SC)+p2*(((ga23:G)-6*Z1)/SC) = p2*((((J (J ol2 (qd rt23)) ga23:Nat):G)-(Z0+9*Z1))/SC):=(by rw [e,e];push_cast;ring);have a1:p3*(((b3:G)-Z0)/SC)+p3*(((ol3:G)-b3-3*Z1)/SC)+p3*((qd (_S SC rt23):G)/SC)+p3*(((gb23:G)-6*Z1)/SC) = p3*((((J (J ol3 (qd (_S SC rt23))) gb23:Nat):G)-(Z0+9*Z1))/SC):=(by rw [e,e];push_cast;ring);dsimp only [qh,qj] at k2 ⊢
     dsimp only at x h4 k3 u0;linarith only [k2,x,h4,k3,u0,g0,g1,e3,e4,e5,e6,b4,e7,e8,e9,a0,a1]
lemma qbo (o0 o1 o2 o3:O) (l0 l1 l2 l3 h0 h1 h2 h3 b0 b1 b2 b3 q r t v j h k i:Nat) (p0 p1 p2 p3:G) (u5:0<=p0) (u6:0<=p1) (u7:0<=p2) (u8:0<=p3) (h9:p0+p1+p2+p3=1) (a2:(l0:G)/SC<=p0) (a3:p0<=(h0:G)/SC) (a4:(l1:G)/SC<=p1) (a5:p1<=(h1:G)/SC) (a6:(l2:G)/SC<=p2) (a7:p2<=(h2:G)/SC) (a8:(l3:G)/SC<=p3) (a9:p3<=(h3:G)/SC) (u9:(q:G)/SC<=p0+p1) (v0:p0+p1<=(r:G)/SC) (v1:(t:G)/SC<=p2+p3) (v2:p2+p3<=(v:G)/SC) (b7:(zi:G)/SC<=p0+p1) (b8:(zi:G)/SC<=p2+p3) (b9:0<p0+p2) (c0:0<p1+p3) (g8:j<=h) (g9:h<=SC) (v3:(j:G)/SC<=p0/(p0+p2)) (e0:p0/(p0+p2)<=(h:G)/SC) (k0:k<=i) (k1:i<=SC) (e1:(k:G)/SC<=p1/(p1+p3)) (e2:p1/(p1+p3)<=(i:G)/SC) (k2:(1/2:G)*o (fun y=>p0*qh o0 y+p1*qh o1 y+p2*qh o2 y+p3*qh o3 y) + (1/2:G)*o (fun z=>p0*qj o0 z+p1*qj o1 z+p2*qj o2 z+p3*qj o3 z) + (p0*z5 o0+p1*z5 o1+p2*z5 o2+p3*z5 o3)<= p0*(((b0:G)-Z0)/SC)+p1*(((b1:G)-Z0)/SC) + p2*(((b2:G)-Z0)/SC)+p3*(((b3:G)-Z0)/SC)) : (1/2:G)*o (fun y=>p0*qh o0 y+p1*qh o1 y+p2*qh o2 y+p3*qh o3 y) + (1/2:G)*o (fun z=>p0*qj o0 z+p1*qj o1 z+p2*qj o2 z+p3*qj o3 z) + (-(p0*log p0+p1*log p1+p2*log p2+p3*log p3)) + (∑ y:O,(p0*qh o0 y+p1*qh o1 y)*log (p0*qh o0 y+p1*qh o1 y)) + (∑ y:O,(p2*qh o2 y+p3*qh o3 y)*log (p2*qh o2 y+p3*qh o3 y)) + (∑ z:O,(p0*qj o0 z+p2*qj o2 z)*log (p0*qj o0 z+p2*qj o2 z)) + (∑ z:O,(p1*qj o1 z+p3*qj o3 z)*log (p1*qj o1 z+p3*qj o3 z)) + (p0*z5 o0+p1*z5 o1+p2*z5 o2+p3*z5 o3)<= (((match zx q5 o0.1 o1.1 l0 h0 l1 h1 q r 0 b0 b1 with
   | P3.mk oi ol0 ol1=> match zx q5 o2.1 o3.1 l2 h2 l3 h3 t v oi b2 b3 with
   | P3.mk oi ol2 ol3=> match wb zz o0.1 o2.1 j h with
   | P2.mk ga02 gb02=>
   let rt02:=zd 1 (qy 4294967295 (zd j (qy h (q3 (J ga02 ol0) (J gb02 ol2)))))
   match wb zz o1.1 o3.1 k i with
   | P2.mk ga13 gb13=>
   let rt13:=zd 1 (qy 4294967295 (zd k (qy i (q3 (J ga13 ol1) (J gb13 ol3)))))
   J oi (jx (J (J ol0 (qd rt02)) ga02) (J (J ol1 (qd rt13)) ga13) (J (J ol2 (qd (_S SC rt02))) gb02) (J (J ol3 (qd (_S SC rt13))) gb13) l0 l1 l2 l3 h0 h1 h2 h3):Nat):G)-482*(SC:G))/SC:=by
 have e:∀ a b:Nat,J a b=a+b:=fun _ _=>rfl
 have x:=kr q5 w4 o0 o1 l0 h0 l1 h1 q r 0 b0 b1 p0 p1 a2 a3 a4 a5 u9 v0 b7 (by linarith only [h9,u7,u8])
 cases c1:zx q5 o0.1 o1.1 l0 h0 l1 h1 q r 0 b0 b1 with
 | mk oi1 ol0 ol1=>
  dsimp only;rw [c1] at x
  have h4:=kr q5 w4 o2 o3 l2 h2 l3 h3 t v oi1 b2 b3 p2 p3 a6 a7 a8 a9 v1 v2 b8 (by linarith only [h9,u5,u6])
  cases c2:zx q5 o2.1 o3.1 l2 h2 l3 h3 t v oi1 b2 b3 with
  | mk oi2 ol2 ol3=>
   dsimp only;rw [c2] at h4
   have k3:=k4 zz qdv xl o0 o2 j h g8 g9 p0 p2 u5 u7 b9 v3 e0
   cases b5:wb zz o0.1 o2.1 j h with
   | mk ga02 gb02=>
    dsimp only;rw [b5] at k3;have u0:=k4 zz qdv xl o1 o3 k i k0 k1 p1 p3 u6 u8 c0 e1 e2
    cases b6:wb zz o1.1 o3.1 k i with
    | mk ga13 gb13=>
     dsimp only;rw [b6] at u0;generalize zd j (qy h (q3 (J ga02 ol0) (J gb02 ol2)))=x02;generalize zd k (qy i (q3 (J ga13 ol1) (J gb13 ol3)))=x13;obtain ⟨u1,g2,g3,h5,u2,g4,h6⟩:=jm x02;obtain ⟨u3,g5,g6,h7,u4,g7,h8⟩:=jm x13;generalize zd 1 (qy 4294967295 x02)=rt02 at u1 g2 g3 h5 u2 g4 h6 ⊢;generalize zd 1 (qy 4294967295 x13)=rt13 at u3 g5 g6 h7 u4 g7 h8 ⊢;have g0:=kf u5 u7 u2 g4;have g1:=kf u6 u8 u4 g7;rw [h6] at g0;rw [h8] at g1;have e3:=_ml (zr rt02 u1 g2) u5;have e4:=_ml (zr (_S SC rt02) g3 h5) u7;have e5:=_ml (zr rt13 u3 g5) u6;have e6:=_ml (zr (_S SC rt13) g6 h7) u8;have b4:=xi oi2 (J (J ol0 (qd rt02)) ga02) (J (J ol1 (qd rt13)) ga13) (J (J ol2 (qd (_S SC rt02))) gb02) (J (J ol3 (qd (_S SC rt13))) gb13) l0 l1 l2 l3 h0 h1 h2 h3 p0 p1 p2 p3 h9 a2 a3 a4 a5 a6 a7 a8 a9;have e7:(((oi1:G)-(0:Nat)-3*Z1)/SC)+(((oi2:G)-oi1-3*Z1)/SC)=((oi2:G)-6*Z1)/SC:=(by push_cast;ring);have e8:p0*(((b0:G)-Z0)/SC)+p0*(((ol0:G)-b0-3*Z1)/SC)+p0*((qd rt02:G)/SC)+p0*(((ga02:G)-6*Z1)/SC) = p0*((((J (J ol0 (qd rt02)) ga02:Nat):G)-(Z0+9*Z1))/SC):=(by rw [e,e];push_cast;ring);have e9:p1*(((b1:G)-Z0)/SC)+p1*(((ol1:G)-b1-3*Z1)/SC)+p1*((qd rt13:G)/SC)+p1*(((ga13:G)-6*Z1)/SC) = p1*((((J (J ol1 (qd rt13)) ga13:Nat):G)-(Z0+9*Z1))/SC):=(by rw [e,e];push_cast;ring);have a0:p2*(((b2:G)-Z0)/SC)+p2*(((ol2:G)-b2-3*Z1)/SC)+p2*((qd (_S SC rt02):G)/SC)+p2*(((gb02:G)-6*Z1)/SC) = p2*((((J (J ol2 (qd (_S SC rt02))) gb02:Nat):G)-(Z0+9*Z1))/SC):=(by rw [e,e];push_cast;ring);have a1:p3*(((b3:G)-Z0)/SC)+p3*(((ol3:G)-b3-3*Z1)/SC)+p3*((qd (_S SC rt13):G)/SC)+p3*(((gb13:G)-6*Z1)/SC) = p3*((((J (J ol3 (qd (_S SC rt13))) gb13:Nat):G)-(Z0+9*Z1))/SC):=(by rw [e,e];push_cast;ring);dsimp only [qh,qj] at k2 ⊢
     dsimp only at x h4 k3 u0;linarith only [k2,x,h4,k3,u0,g0,g1,e3,e4,e5,e6,b4,e7,e8,e9,a0,a1]
lemma vd (o0 o1 o2 o3:O) (l0 l1 l2 l3 h0 h1 h2 h3:Nat) (e8:Bool) (a7:l0<=h0) (a8:l1<=h1) (a9:l2<=h2) (b4:l3<=h3) (b5:l0+l1+l2+l3<=SC) (b6:SC<=h0+h1+h2+h3) (p:I×I->G) (hp:qf p) (q:(l0:G)/SC<=p (0,0)) (r:p (0,0)<=(h0:G)/SC) (t:(l1:G)/SC<=p (0,1)) (v:p (0,1)<=(h1:G)/SC) (x:(l2:G)/SC<=p (1,0)) (h4:p (1,0)<=(h2:G)/SC) (h5:(l3:G)/SC<=p (1,1)) (h6:p (1,1)<=(h3:G)/SC) (g1:(zi:G)/SC<=p (0,0)+p (0,1)) (g2:(zi:G)/SC<=p (1,0)+p (1,1)) (g3:(zi:G)/SC<=p (0,0)+p (1,0)) (g4:(zi:G)/SC<=p (0,1)+p (1,1)) : qo qh qj z5 (q4 p (ku o0 o1 o2 o3))<= ((wx o0.1 o1.1 o2.1 o3.1 l0 l1 l2 l3 h0 h1 h2 h3 e8:G)-482*(SC:G))/SC:=by
 set h:=p (0,0);set i:=p (0,1);set j:=p (1,0);set k:=p (1,1);have h7:=hp.1 (0,0);have h8:=hp.1 (0,1);have h9:=hp.1 (1,0);have g0:=hp.1 (1,1)
 have b:h+i+j+k=1:=by
  have:=hp.2;rw [_sp,_f2,_f2,_f2] at this;linarith
 have a:(0:G)<(zi:G)/SC:=(by dsimp [zi,SC];positivity);have e:=qdf l0 l1 l2 l3 h0 h1 h2 h3 a7 a8 a9 b4 b5 b6
 unfold wx
 cases hc:qb7 l0 l1 l2 l3 h0 h1 h2 h3 with
 | mk c0 c1 c2 c3=>
  dsimp only;rw [hc] at e;dsimp only at e;have g5:=w8 q5 xx w4 o0 o1 o2 o3 c0 c1 c2 c3 (kx o0.1) (kx o1.1) (kx o2.1) (kx o3.1) 0 e h i j k h7 h8 h9 g0;dsimp only [Fin.val_zero] at g5
  cases b7:ke q5 o0.1 o1.1 o2.1 o3.1 c0 c1 c2 c3 0 (kx o0.1) (kx o1.1) (kx o2.1) (kx o3.1) with
  | mk u0 u1 u2 u3=>
   dsimp only;rw [b7] at g5;have g6:=w8 q5 xx w4 o0 o1 o2 o3 c0 c1 c2 c3 u0 u1 u2 u3 1 e h i j k h7 h8 h9 g0;dsimp only [Fin.val_one] at g6
   cases b8:ke q5 o0.1 o1.1 o2.1 o3.1 c0 c1 c2 c3 1 u0 u1 u2 u3 with
   | mk v0 v1 v2 v3=>
    dsimp only;rw [b8] at g6;have g7:=w8 q5 xx w4 o0 o1 o2 o3 c0 c1 c2 c3 v0 v1 v2 v3 2 e h i j k h7 h8 h9 g0;dsimp only [Fin.val_two] at g7
    cases b9:ke q5 o0.1 o1.1 o2.1 o3.1 c0 c1 c2 c3 2 v0 v1 v2 v3 with
    | mk w0 w1 w2 w3=>
     dsimp only;rw [b9] at g7;have g8:=w8 zz qa6 xl o0 o1 o2 o3 c0 c1 c2 c3 w0 w1 w2 w3 0 e h i j k h7 h8 h9 g0;dsimp only [Fin.val_zero] at g8
     cases c4:ke zz o0.1 o1.1 o2.1 o3.1 c0 c1 c2 c3 0 w0 w1 w2 w3 with
     | mk x0 x1 x2 x3=>
      dsimp only;rw [c4] at g8;have g9:=w8 zz qa6 xl o0 o1 o2 o3 c0 c1 c2 c3 x0 x1 x2 x3 1 e h i j k h7 h8 h9 g0;dsimp only [Fin.val_one] at g9
      cases c5:ke zz o0.1 o1.1 o2.1 o3.1 c0 c1 c2 c3 1 x0 x1 x2 x3 with
      | mk y0 y1 y2 y3=>
       dsimp only;rw [c5] at g9;have k0:=w8 zz qa6 xl o0 o1 o2 o3 c0 c1 c2 c3 y0 y1 y2 y3 2 e h i j k h7 h8 h9 g0;dsimp only [Fin.val_two] at k0
       cases c6:ke zz o0.1 o1.1 o2.1 o3.1 c0 c1 c2 c3 2 y0 y1 y2 y3 with
       | mk b0 b1 b2 b3=>
        dsimp only;rw [c6] at k0
        have k1:(1/2:G)*o (fun y=>h*qh o0 y+i*qh o1 y+j*qh o2 y+k*qh o3 y) +(1/2:G)*o (fun z=>h*qj o0 z+i*qj o1 z+j*qj o2 z+k*qj o3 z) +(h*z5 o0+i*z5 o1+j*z5 o2+k*z5 o3)<= h*(((b0:G)-Z0)/SC)+i*(((b1:G)-Z0)/SC) +j*(((b2:G)-Z0)/SC)+k*(((b3:G)-Z0)/SC):=by
          have hY:=qa7 q5 w4 xx o0 o1 o2 o3 c0 c1 c2 c3 e h i j k h7 h8 h9 g0 b;have hZ:=qa7 zz xl qa6 o0 o1 o2 o3 c0 c1 c2 c3 e h i j k h7 h8 h9 g0 b;dsimp only [Fin.val_zero,Fin.val_one,Fin.val_two] at hY hZ;have a3:=_ml (xy o0) h7;have a4:=_ml (xy o1) h8;have a5:=_ml (xy o2) h9;have a6:=_ml (xy o3) g0;have t0:=g5.2;have t1:=g6.2;have t2:=g7.2;have t3:=g8.2;have t4:=g9.2;have t5:=k0.2;dsimp only at t0 t1 t2 t3 t4 t5;dsimp only [qh,qj] at *
          have e9:h*(((kx o0.1:G)-Z0)/SC)+h*(((u0:G)-kx o0.1)/SC)+h*(((v0:G)-u0)/SC) +h*(((w0:G)-v0)/SC)+h*(((x0:G)-w0)/SC)+h*(((y0:G)-x0)/SC)+h*(((b0:G)-y0)/SC)=h*(((b0:G)-Z0)/SC):=(by ring);have a0:i*(((kx o1.1:G)-Z0)/SC)+i*(((u1:G)-kx o1.1)/SC)+i*(((v1:G)-u1)/SC) +i*(((w1:G)-v1)/SC)+i*(((x1:G)-w1)/SC)+i*(((y1:G)-x1)/SC)+i*(((b1:G)-y1)/SC)=i*(((b1:G)-Z0)/SC):=(by ring);have a1:j*(((kx o2.1:G)-Z0)/SC)+j*(((u2:G)-kx o2.1)/SC)+j*(((v2:G)-u2)/SC) +j*(((w2:G)-v2)/SC)+j*(((x2:G)-w2)/SC)+j*(((y2:G)-x2)/SC)+j*(((b2:G)-y2)/SC)=j*(((b2:G)-Z0)/SC):=(by ring);have a2:k*(((kx o3.1:G)-Z0)/SC)+k*(((u3:G)-kx o3.1)/SC)+k*(((v3:G)-u3)/SC) +k*(((w3:G)-v3)/SC)+k*(((x3:G)-w3)/SC)+k*(((y3:G)-x3)/SC)+k*(((b3:G)-y3)/SC)=k*(((b3:G)-Z0)/SC):=(by ring);linarith only [hY,hZ,a3,a4,a5,a6,t0,t1,t2,t3,t4,t5,e9,a0,a1,a2]
        rw [qar o0 o1 o2 o3 p]
        cases e8
        · rw [cond_false];obtain ⟨k2,k3,e0,e1⟩:=jl l0 h0 l1 h1 h i q r t v (by linarith only [g1,a])
          obtain ⟨u4,u5,e2,e3⟩:=jl l2 h2 l3 h3 j k x h4 h5 h6 (by linarith only [g2,a])
          exact qbn o0 o1 o2 o3 l0 l1 l2 l3 h0 h1 h2 h3 b0 b1 b2 b3 (zd (J l0 l2) (_S SC (J h1 h3))) (qy (J h0 h2) (_S SC (J l1 l3))) (zd (J l1 l3) (_S SC (J h0 h2))) (qy (J h1 h3) (_S SC (J l0 l2))) (cond (_E (J l0 h1) 0) 0 (_D (H l0 SC) (J l0 h1))) (cond (_E (J h0 l1) 0) SC (qy SC (_D (_S (J (H h0 SC) (J h0 l1)) 1) (J h0 l1)))) (cond (_E (J l2 h3) 0) 0 (_D (H l2 SC) (J l2 h3))) (cond (_E (J h2 l3) 0) SC (qy SC (_D (_S (J (H h2 SC) (J h2 l3)) 1) (J h2 l3)))) h i j k h7 h8 h9 g0 b q r t v x h4 h5 h6 (vb l0 l2 h1 h3 h j i k (by linarith only [b]) q x v h6) (vc h0 h2 l1 l3 h j i k (by linarith only [b]) r h4 t h5 (by omega)) (vb l1 l3 h0 h2 i k h j (by linarith only [b]) t h5 r h4) (vc h1 h3 l0 l2 i k h j (by linarith only [b]) v h6 q x (by omega)) g3 g4 (by linarith only [g1,a]) (by linarith only [g2,a]) k2 k3 e0 e1 u4 u5 e2 e3 k1
        · rw [cond_true];obtain ⟨u6,u7,e4,e5⟩:=jl l0 h0 l2 h2 h j q r x h4 (by linarith only [g3,a])
          obtain ⟨u8,u9,e6,e7⟩:=jl l1 h1 l3 h3 i k t v h5 h6 (by linarith only [g4,a])
          exact qbo o0 o1 o2 o3 l0 l1 l2 l3 h0 h1 h2 h3 b0 b1 b2 b3 (zd (J l0 l1) (_S SC (J h2 h3))) (qy (J h0 h1) (_S SC (J l2 l3))) (zd (J l2 l3) (_S SC (J h0 h1))) (qy (J h2 h3) (_S SC (J l0 l1))) (cond (_E (J l0 h2) 0) 0 (_D (H l0 SC) (J l0 h2))) (cond (_E (J h0 l2) 0) SC (qy SC (_D (_S (J (H h0 SC) (J h0 l2)) 1) (J h0 l2)))) (cond (_E (J l1 h3) 0) 0 (_D (H l1 SC) (J l1 h3))) (cond (_E (J h1 l3) 0) SC (qy SC (_D (_S (J (H h1 SC) (J h1 l3)) 1) (J h1 l3)))) h i j k h7 h8 h9 g0 b q r t v x h4 h5 h6 (vb l0 l1 h2 h3 h i j k b q t h4 h6) (vc h0 h1 l2 l3 h i j k b r v x h5 (by omega)) (vb l2 l3 h0 h1 j k h i (by linarith only [b]) x h5 r v) (vc h2 h3 l0 l1 j k h i (by linarith only [b]) h4 h6 q t (by omega)) g1 g2 (by linarith only [g3,a]) (by linarith only [g4,a]) u6 u7 e4 e5 u8 u9 e6 e7 k1
lemma qa8 (o0 o1 o2 o3:O) (a:Bool) (fuel w rem:Nat) (ws:List Nat) (l0 l1 l2 l3 h0 h1 h2 h3:Nat) (b:qc1 (q6 o0.1 o1.1 o2.1 o3.1 a fuel w rem ws l0 l1 l2 l3 h0 h1 h2 h3)=true) (p:I×I->G) (hp:qf p) (u4:(l0:G)/SC<=p (0,0)) (u5:p (0,0)<=(h0:G)/SC) (u6:(l1:G)/SC<=p (0,1)) (u7:p (0,1)<=(h1:G)/SC) (u8:(l2:G)/SC<=p (1,0)) (u9:p (1,0)<=(h2:G)/SC) (v0:(l3:G)/SC<=p (1,1)) (v1:p (1,1)<=(h3:G)/SC) (h7:(zi:G)/SC<=p (0,0)+p (0,1)) (h8:(zi:G)/SC<=p (1,0)+p (1,1)) (h9:(zi:G)/SC<=p (0,0)+p (1,0)) (g0:(zi:G)/SC<=p (0,1)+p (1,1)) (g7:a=true->p (1,0)<=p (0,1)) : qo qh qj z5 (q4 p (ku o0 o1 o2 o3))<=x8:=by
 induction fuel generalizing w rem ws l0 l1 l2 l3 h0 h1 h2 h3 with
 | zero=>
  have h0:q6 o0.1 o1.1 o2.1 o3.1 a 0 w rem ws l0 l1 l2 l3 h0 h1 h2 h3=CRes.fail:=rfl;rw [h0] at b;cases b
 | succ fuel ih=>
  have x:(0:G)<(SC:G):=by dsimp [SC];positivity
  have g3:p (0,0)+p (0,1)+p (1,0)+p (1,1)=1:=by
   have:=hp.2;rw [_sp,_f2,_f2,_f2] at this;linarith
  have ht:=qan a l0 l1 l2 l3 h0 h1 h2 h3 (p (0,0)) (p (0,1)) (p (1,0)) (p (1,1)) g3 u4 u5 u6 u7 u8 u9 v0 v1 h7 h8 h9 g0 g7
  have g4:q6 o0.1 o1.1 o2.1 o3.1 a (fuel+1) w rem ws l0 l1 l2 l3 h0 h1 h2 h3 =
     let (tok,w,rem,ws):=
       match rem with
       | 0=> match ws with | []=>(7,0,0,[]) | w0 :: ws0=>(Nat.mod w0 8,_D w0 8,17,ws0)
       | r+1=>(Nat.mod w 8,_D w 8,r,ws)
     cond (_E tok 4) (match w7 a l0 l1 l2 l3 h0 h1 h2 h3 with
        | Box4.empty=>CRes.ok w rem ws
        | Box4.mk _ _ _ _ _ _ _ _=>CRes.fail)
     (cond (_E tok 5) (match w7 a l0 l1 l2 l3 h0 h1 h2 h3 with
        | Box4.empty=>CRes.ok w rem ws
        | Box4.mk l0 l1 l2 l3 h0 h1 h2 h3=>
          cond (_L (wx o0.1 o1.1 o2.1 o3.1 l0 l1 l2 l3 h0 h1 h2 h3 false) wo) (CRes.ok w rem ws) CRes.fail)
     (cond (_E tok 6) (match w7 a l0 l1 l2 l3 h0 h1 h2 h3 with
        | Box4.empty=>CRes.ok w rem ws
        | Box4.mk l0 l1 l2 l3 h0 h1 h2 h3=>
          cond (_L (wx o0.1 o1.1 o2.1 o3.1 l0 l1 l2 l3 h0 h1 h2 h3 true) wo) (CRes.ok w rem ws) CRes.fail)
     (match w7 a l0 l1 l2 l3 h0 h1 h2 h3 with
      | Box4.empty=>CRes.fail
      | Box4.mk l0 l1 l2 l3 h0 h1 h2 h3=>
        cond (_E tok 0) (let m:=_D (J l0 h0) 2
           match q6 o0.1 o1.1 o2.1 o3.1 a fuel w rem ws l0 l1 l2 l3 m h1 h2 h3 with
           | CRes.fail=>CRes.fail
           | CRes.ok w rem ws=>q6 o0.1 o1.1 o2.1 o3.1 a fuel w rem ws m l1 l2 l3 h0 h1 h2 h3)
        (cond (_E tok 1) (let m:=_D (J l1 h1) 2
           match q6 o0.1 o1.1 o2.1 o3.1 a fuel w rem ws l0 l1 l2 l3 h0 m h2 h3 with
           | CRes.fail=>CRes.fail
           | CRes.ok w rem ws=>q6 o0.1 o1.1 o2.1 o3.1 a fuel w rem ws l0 m l2 l3 h0 h1 h2 h3)
        (cond (_E tok 2) (let m:=_D (J l2 h2) 2
           match q6 o0.1 o1.1 o2.1 o3.1 a fuel w rem ws l0 l1 l2 l3 h0 h1 m h3 with
           | CRes.fail=>CRes.fail
           | CRes.ok w rem ws=>q6 o0.1 o1.1 o2.1 o3.1 a fuel w rem ws l0 l1 m l3 h0 h1 h2 h3)
        (cond (_E tok 3) (let m:=_D (J l3 h3) 2
           match q6 o0.1 o1.1 o2.1 o3.1 a fuel w rem ws l0 l1 l2 l3 h0 h1 h2 m with
           | CRes.fail=>CRes.fail
           | CRes.ok w rem ws=>q6 o0.1 o1.1 o2.1 o3.1 a fuel w rem ws l0 l1 l2 m h0 h1 h2 h3)
          CRes.fail)))))):=rfl
  rw [g4] at b
  generalize (match rem with
   | 0=> match ws with | []=>(7,0,0,[]) | w0 :: ws0=>(Nat.mod w0 8,_D w0 8,17,ws0)
   | r+1=>(Nat.mod w 8,_D w 8,r,ws))=tup at b
  rcases tup with ⟨tok,w',rem',ws'⟩;dsimp only at b
  cases g1:w7 a l0 l1 l2 l3 h0 h1 h2 h3 with
  | empty=>rw [g1] at ht;exact False.elim ht
  | mk a0 a1 a2 a3 b0 b1 b2 b3=>
   rw [g1] at ht;dsimp only at ht;obtain ⟨k2,k3,u0,u1,u2,u3,e,h,i,j,k,q,t,v⟩:=ht;rw [g1] at b;dsimp only at b
   have g2:((wo:G)-482*(SC:G))/SC<=x8:=by
     dsimp [wo,SC,x8];norm_num
   cases h4:_E tok 4
   · rw [h4,cond_false] at b
     cases h5:_E tok 5
     · rw [h5,cond_false] at b
       cases h6:_E tok 6
       · rw [h6,cond_false] at b
         cases g8:_E tok 0
         · rw [g8,cond_false] at b
           cases g9:_E tok 1
           · rw [g9,cond_false] at b
             cases k0:_E tok 2
             · rw [k0,cond_false] at b
               cases k1:_E tok 3
               · rw [k1,cond_false] at b;cases b
               · rw [k1,cond_true] at b;set m:=_D (J a3 b3) 2
                 cases hl:q6 o0.1 o1.1 o2.1 o3.1 a fuel w' rem' ws' a0 a1 a2 a3 b0 b1 b2 m with
                 | fail=>rw [hl] at b;cases b
                 | ok w1 rem1 ws1=>
                   rw [hl] at b
                   by_cases hpm:p (1,1)<=(m:G)/SC
                   · exact ih w' rem' ws' a0 a1 a2 a3 b0 b1 b2 m (by rw [hl];rfl) e h i j k q t hpm
                   · exact ih w1 rem1 ws1 a0 a1 a2 m b0 b1 b2 b3 b e h i j k q (le_of_not_ge hpm) v
             · rw [k0,cond_true] at b;set m:=_D (J a2 b2) 2
               cases hl:q6 o0.1 o1.1 o2.1 o3.1 a fuel w' rem' ws' a0 a1 a2 a3 b0 b1 m b3 with
               | fail=>rw [hl] at b;cases b
               | ok w1 rem1 ws1=>
                 rw [hl] at b
                 by_cases hpm:p (1,0)<=(m:G)/SC
                 · exact ih w' rem' ws' a0 a1 a2 a3 b0 b1 m b3 (by rw [hl];rfl) e h i j k hpm t v
                 · exact ih w1 rem1 ws1 a0 a1 m a3 b0 b1 b2 b3 b e h i j (le_of_not_ge hpm) q t v
           · rw [g9,cond_true] at b;set m:=_D (J a1 b1) 2
             cases hl:q6 o0.1 o1.1 o2.1 o3.1 a fuel w' rem' ws' a0 a1 a2 a3 b0 m b2 b3 with
             | fail=>rw [hl] at b;cases b
             | ok w1 rem1 ws1=>
               rw [hl] at b
               by_cases hpm:p (0,1)<=(m:G)/SC
               · exact ih w' rem' ws' a0 a1 a2 a3 b0 m b2 b3 (by rw [hl];rfl) e h i hpm k q t v
               · exact ih w1 rem1 ws1 a0 m a2 a3 b0 b1 b2 b3 b e h (le_of_not_ge hpm) j k q t v
         · rw [g8,cond_true] at b;set m:=_D (J a0 b0) 2
           cases hl:q6 o0.1 o1.1 o2.1 o3.1 a fuel w' rem' ws' a0 a1 a2 a3 m b1 b2 b3 with
           | fail=>rw [hl] at b;cases b
           | ok w1 rem1 ws1=>
             rw [hl] at b
             by_cases hpm:p (0,0)<=(m:G)/SC
             · exact ih w' rem' ws' a0 a1 a2 a3 m b1 b2 b3 (by rw [hl];rfl) e hpm i j k q t v
             · exact ih w1 rem1 ws1 m a1 a2 a3 b0 b1 b2 b3 b (le_of_not_ge hpm) h i j k q t v
       · rw [h6,cond_true] at b;set ev:=wx o0.1 o1.1 o2.1 o3.1 a0 a1 a2 a3 b0 b1 b2 b3 true
         cases y:_L ev wo
         · rw [y,cond_false] at b;cases b
         · have g5:=zq y;have g6:=vd o0 o1 o2 o3 a0 a1 a2 a3 b0 b1 b2 b3 true k2 k3 u0 u1 u2 u3 p hp e h i j k q t v h7 h8 h9 g0;have z:((ev:G)-482*SC)/SC<=((wo:G)-482*SC)/SC:= _dl (by linarith [Nat.cast_le (α:=G).mpr g5]) (_lo x)
           exact _lt g6 (_lt z g2)
     · rw [h5,cond_true] at b;set ev:=wx o0.1 o1.1 o2.1 o3.1 a0 a1 a2 a3 b0 b1 b2 b3 false
       cases y:_L ev wo
       · rw [y,cond_false] at b;cases b
       · have g5:=zq y;have g6:=vd o0 o1 o2 o3 a0 a1 a2 a3 b0 b1 b2 b3 false k2 k3 u0 u1 u2 u3 p hp e h i j k q t v h7 h8 h9 g0;have z:((ev:G)-482*SC)/SC<=((wo:G)-482*SC)/SC:= _dl (by linarith [Nat.cast_le (α:=G).mpr g5]) (_lo x)
         exact _lt g6 (_lt z g2)
   · rw [h4,cond_true] at b;cases b
lemma vy (o0 o1 o2 o3:O) (b:Bool) (ws:List Nat) (l0 l1 l2 l3 h0 h1 h2 h3:Nat) (e:wi o0.1 o1.1 o2.1 o3.1 b ws l0 l1 l2 l3 h0 h1 h2 h3=true) (p:I×I->G) (hp:qf p) (r:(l0:G)/SC<=p (0,0)) (t:p (0,0)<=(h0:G)/SC) (v:(l1:G)/SC<=p (0,1)) (x:p (0,1)<=(h1:G)/SC) (y:(l2:G)/SC<=p (1,0)) (z:p (1,0)<=(h2:G)/SC) (h4:(l3:G)/SC<=p (1,1)) (h5:p (1,1)<=(h3:G)/SC) (h:k8<=p (0,0)+p (0,1)) (i:k8<=p (1,0)+p (1,1)) (j:k8<=p (0,0)+p (1,0)) (k:k8<=p (0,1)+p (1,1)) (q:b=true->p (1,0)<=p (0,1)) : qo qh qj z5 (q4 p (ku o0 o1 o2 o3))<=x8:=by
 dsimp only [wi] at e;have a:(zi:G)/SC<=k8:=(by dsimp [zi,SC,k8];norm_num);exact qa8 o0 o1 o2 o3 b 45 0 0 ws l0 l1 l2 l3 h0 h1 h2 h3 e p hp r t v x y z h4 h5 (_lt a h) (_lt a i) (_lt a j) (_lt a k) q
def z3 (o0 o1 o2 o3:O) (sym12:Bool) (l0 l1 l2 l3 h0 h1 h2 h3:Nat):Prop:= ∀ p:I×I->G,qf p-> (l0:G)/SC<=p (0,0)->p (0,0)<=(h0:G)/SC-> (l1:G)/SC<=p (0,1)->p (0,1)<=(h1:G)/SC-> (l2:G)/SC<=p (1,0)->p (1,0)<=(h2:G)/SC-> (l3:G)/SC<=p (1,1)->p (1,1)<=(h3:G)/SC-> k8<=p (0,0)+p (0,1)->k8<=p (1,0)+p (1,1)-> k8<=p (0,0)+p (1,0)->k8<=p (0,1)+p (1,1)-> (sym12=true->p (1,0)<=p (0,1))-> qo qh qj z5 (q4 p (ku o0 o1 o2 o3))<=x8
lemma l {o0 o1 o2 o3:O} {sym12:Bool} {ws:List Nat} {l0 l1 l2 l3 h0 h1 h2 h3:Nat} (hok:wi o0.1 o1.1 o2.1 o3.1 sym12 ws l0 l1 l2 l3 h0 h1 h2 h3=true) : z3 o0 o1 o2 o3 sym12 l0 l1 l2 l3 h0 h1 h2 h3:= fun p hp hl0 hh0 hl1 hh1 hl2 hh2 hl3 hh3 hm01 hm23 hm02 hm13 hsym=>
 vy o0 o1 o2 o3 sym12 ws l0 l1 l2 l3 h0 h1 h2 h3 hok p hp hl0 hh0 hl1 hh1 hl2 hh2 hl3 hh3 hm01 hm23 hm02 hm13 hsym
lemma qg {o0 o1 o2 o3:O} {b:Bool} {l0 l1 l2 l3 h0 h1 h2 h3 a0 a1 a2 a3 b0 b1 b2 b3:Nat} (ht:w7 b l0 l1 l2 l3 h0 h1 h2 h3=Box4.mk a0 a1 a2 a3 b0 b1 b2 b3) (h:z3 o0 o1 o2 o3 b a0 a1 a2 a3 b0 b1 b2 b3) : z3 o0 o1 o2 o3 b l0 l1 l2 l3 h0 h1 h2 h3:=by
 intro p hp hl0 hh0 hl1 hh1 hl2 hh2 hl3 hh3 hm01 hm23 hm02 hm13 hsym;have a:(zi:G)/SC<=k8:=by dsimp [zi,SC,k8];norm_num
 have e:p (0,0)+p (0,1)+p (1,0)+p (1,1)=1:=by
  have:=hp.2;rw [_sp,_f2,_f2,_f2] at this;linarith
 have y:=qan b l0 l1 l2 l3 h0 h1 h2 h3 (p (0,0)) (p (0,1)) (p (1,0)) (p (1,1)) e hl0 hh0 hl1 hh1 hl2 hh2 hl3 hh3 (_lt a hm01) (_lt a hm23) (_lt a hm02) (_lt a hm13) hsym;rw [ht] at y;obtain ⟨_,_,_,_,_,_,i,j,k,q,r,t,v,x⟩:=y;exact h p hp i j k q r t v x hm01 hm23 hm02 hm13 hsym
lemma qn {o0 o1 o2 o3:O} {sym12:Bool} {l0 l1 l2 l3 h0 h1 h2 h3 m:Nat} (hL:z3 o0 o1 o2 o3 sym12 l0 l1 l2 l3 m h1 h2 h3) (hR:z3 o0 o1 o2 o3 sym12 m l1 l2 l3 h0 h1 h2 h3) : z3 o0 o1 o2 o3 sym12 l0 l1 l2 l3 h0 h1 h2 h3:=fun p hp hl0 hh0 hl1 hh1 hl2 hh2 hl3 hh3 hm01 hm23 hm02 hm13 hsym=>
 if h:p (0,0)<=(m:G)/SC then hL p hp hl0 h hl1 hh1 hl2 hh2 hl3 hh3 hm01 hm23 hm02 hm13 hsym
 else hR p hp (le_of_not_ge h) hh0 hl1 hh1 hl2 hh2 hl3 hh3 hm01 hm23 hm02 hm13 hsym
lemma zj {o0 o1 o2 o3:O} {sym12:Bool} {l0 l1 l2 l3 h0 h1 h2 h3 m:Nat} (hL:z3 o0 o1 o2 o3 sym12 l0 l1 l2 l3 h0 m h2 h3) (hR:z3 o0 o1 o2 o3 sym12 l0 m l2 l3 h0 h1 h2 h3) : z3 o0 o1 o2 o3 sym12 l0 l1 l2 l3 h0 h1 h2 h3:=fun p hp hl0 hh0 hl1 hh1 hl2 hh2 hl3 hh3 hm01 hm23 hm02 hm13 hsym=>
 if h:p (0,1)<=(m:G)/SC then hL p hp hl0 hh0 hl1 h hl2 hh2 hl3 hh3 hm01 hm23 hm02 hm13 hsym
 else hR p hp hl0 hh0 (le_of_not_ge h) hh1 hl2 hh2 hl3 hh3 hm01 hm23 hm02 hm13 hsym
lemma qv {o0 o1 o2 o3:O} {sym12:Bool} {l0 l1 l2 l3 h0 h1 h2 h3 m:Nat} (hL:z3 o0 o1 o2 o3 sym12 l0 l1 l2 l3 h0 h1 m h3) (hR:z3 o0 o1 o2 o3 sym12 l0 l1 m l3 h0 h1 h2 h3) : z3 o0 o1 o2 o3 sym12 l0 l1 l2 l3 h0 h1 h2 h3:=fun p hp hl0 hh0 hl1 hh1 hl2 hh2 hl3 hh3 hm01 hm23 hm02 hm13 hsym=>
 if h:p (1,0)<=(m:G)/SC then hL p hp hl0 hh0 hl1 hh1 hl2 h hl3 hh3 hm01 hm23 hm02 hm13 hsym
 else hR p hp hl0 hh0 hl1 hh1 (le_of_not_ge h) hh2 hl3 hh3 hm01 hm23 hm02 hm13 hsym
lemma qw {o0 o1 o2 o3:O} {sym12:Bool} {l0 l1 l2 l3 h0 h1 h2 h3 m:Nat} (hL:z3 o0 o1 o2 o3 sym12 l0 l1 l2 l3 h0 h1 h2 m) (hR:z3 o0 o1 o2 o3 sym12 l0 l1 l2 m h0 h1 h2 h3) : z3 o0 o1 o2 o3 sym12 l0 l1 l2 l3 h0 h1 h2 h3:=fun p hp hl0 hh0 hl1 hh1 hl2 hh2 hl3 hh3 hm01 hm23 hm02 hm13 hsym=>
 if h:p (1,1)<=(m:G)/SC then hL p hp hl0 hh0 hl1 hh1 hl2 hh2 hl3 h hm01 hm23 hm02 hm13 hsym
 else hR p hp hl0 hh0 hl1 hh1 hl2 hh2 (le_of_not_ge h) hh3 hm01 hm23 hm02 hm13 hsym
lemma ky {o0 o1 o2 o3:O} {b:Bool} (h:z3 o0 o1 o2 o3 b 0 0 0 0 SC SC SC SC) : ∀ p:I×I->G,qf p-> k8<=p (0,0)+p (0,1)->k8<=p (1,0)+p (1,1)-> k8<=p (0,0)+p (1,0)->k8<=p (0,1)+p (1,1)-> (b=true->p (1,0)<=p (0,1))-> qo qh qj z5 (q4 p (ku o0 o1 o2 o3))<=x8:=by
 intro p hp hm01 hm23 hm02 hm13 hsym;have e:(0:G)<(SC:G):=by dsimp [SC];positivity
 have a:∀ uv:I×I,p uv<=(SC:G)/SC:=fun uv=> by
  rw [_ds (_ng e)];have i:=hp.2;rw [_sp,_f2,_f2,_f2] at i;have:=hp.1 (0,0);have:=hp.1 (0,1);have:=hp.1 (1,0);have:=hp.1 (1,1);rcases uv with ⟨u,v⟩;fin_cases u <;> fin_cases v <;> dsimp <;> linarith
 exact h p hp (by simp [hp.1 (0,0)]) (a (0,0)) (by simp [hp.1 (0,1)]) (a (0,1)) (by simp [hp.1 (1,0)]) (a (1,0)) (by simp [hp.1 (1,1)]) (a (1,1)) hm01 hm23 hm02 hm13 hsym
section
open scoped Classical
lemma v4 (x:O):∑ y:O,qh x y=1:=by
 fin_cases x <;> rw [_f3] <;> dsimp [qh,q5] <;> norm_num
lemma qct (x:O):∑ z:O,qj x z=1:=by
 fin_cases x <;> rw [_f3] <;> dsimp [qj,zz,q5] <;> norm_num
lemma qeq:IsBC kg:=by
 refine ⟨fun x yz=>_mn (_dn (Nat.cast_nonneg _) (by norm_num)) (_dn (Nat.cast_nonneg _) (by norm_num)),fun x=>?_⟩
 rw [_sp];simp_rw [kg,← _ms,qct,_mo];exact v4 x
lemma qd3 (x y:O):qh x y=∑ z:O,kg x (y,z):=by
 simp_rw [kg,← _ms,qct,_mo]
lemma qd4 (x z:O):qj x z=∑ y:O,kg x (y,z):=by
 simp_rw [kg,← _sm,v4,_om]
lemma qdi (x y:O):(12:G)/300<=qh x y:=by
 fin_cases x <;> fin_cases y <;> dsimp [qh,q5] <;> norm_num
lemma qd5 (x y:O):qh x y<=225/300:=by
 fin_cases x <;> fin_cases y <;> dsimp [qh,q5] <;> norm_num
lemma qen (x y:O):0<qh x y:= _lll (by norm_num) (qdi x y)
lemma qd6 (x y:O):qj x y=qh (qu x) y:=by
 fin_cases x <;> fin_cases y <;> rfl
lemma qd7 (x:O):z5 (qu x)=z5 x:=by
 fin_cases x <;> rfl
lemma qd8:log ((225/300:G)/(12/300))<=294/100:=by
 have e:(225/300:G)/(12/300)=((4:G)/75)⁻¹:=(by norm_num);rw [e,Real.log_inv]
 have h:((229064922:Nat):G)/SC<=4/75:=(by dsimp [SC];norm_num);have a:=_ll (by dsimp [SC];positivity) h
 have b:=zr 229064922 (by omega) (by dsimp [SC];omega)
 have i:qd 229064922=12589381343:=rfl;rw [i] at b;dsimp [SC] at a b;norm_num at a b;linarith
lemma qej:j6+k8*(294/100)<=x8:=by
 dsimp [j6,k8,x8];norm_num
abbrev _s2:=2147483648
abbrev _s4:=1073741824
abbrev _s8:=536870912
abbrev _s6:=268435456
def zt:=wi 0 1 2 0 true
def z8:=wi 0 2 1 1 false
lemma qd9:jy [17922825457037636,3429638211173500,17451357139435279,9781200327330626,1841668163632232,6403555515088847,18014183520934643,18000444613659071,3] 0 0 0 SC SC SC=true:=rfl
lemma qeb:∀ p:O->G,qf p->qbd qh qj z5 p<=j6:= qab _ qd9
set_option maxHeartbeats 1200000 in
lemma qdy:wi 0 0 1 2 false [15437301537154266,8461161646198150,7367542309612947,5397073551386003,4920785751436694,5397169073337219,12868002557301680,7086066653125485,12867062093620825,13148902502443885,3145369025801646,15119227338058770,13892752921797046,5096634530181238,14204416600318480,7675924442678958,15210490428353681,2773979410568054,392807963499] 0 0 0 0 SC SC SC SC=true:=rfl
set_option maxHeartbeats 1200000 in
lemma qdz:wi 0 1 1 2 false [12867199526253259,12867436712079965,7073926178724397,7648870445811009,15226430820791880,15222865228766061,3860228252031853,4827870365587147,3860228252066197,6112006052842344,2452921358932568,13184590881968466,7680869159986838,15439056263146928,14390870568702024,7322110445333942,30157535931790] 0 0 0 0 SC SC SC SC=true:=rfl
set_option maxHeartbeats 1200000 in
lemma qd0:wi 0 1 2 1 false [11288806649594435,8360872263880005,6152181010328083,1584539748557362,15095665768639341,7344102267623043,12691680281181586,6151771562189162,5082852036142745,13641493299158069,13611318739808501,1926814944160822,13625334634546842,8642302378110389,15414086642379794,15437215024490078,12669514680902710,1608379717296173] 0 0 0 0 SC SC SC SC=true:=rfl
set_option maxHeartbeats 9600000 in
lemma ve:(zt [15299736204486163,5547977851964227,15229765335867523,12696118766559262,1929700890437130,240869128544275,241221305589842,3845379442694786,94546792] 0 0 0 0 _s8 SC _s8 _s2 && (zt [11457103195046400,14030439292953221,15262336843716016,13725399175687217,1907775917024150,438] 0 _s8 0 2415919104 _s6 939524096 _s6 3221225472 && (zt [13822012360949889,4575126683607446,15200668901664136,4178282813262854,3055629620571186,1903667850994096,7361473929] 0 939524096 0 2818572288 67108864 1140850688 134217728 3221225472 && (zt [1908089421496833,2330293340169302,3970353916831152,15229337817259190,4551343307582576,522326018387334,4157719214320650,13748380211637632,13518914404802992,15414180375456822,15211801721790528,13611281825861006,4156618080578993,4159874302255542,6430139533594742,15209052686577032,13748420918078486,4159874313494614,14030783171298358,14033078561735694,2489759638946438,15418595819592882,6] 0 939524096 134217728 2818572288 67108864 1140850688 _s6 3221225472 && (zt [433] 67108864 939524096 0 2751463424 134217728 1140850688 _s6 3221225472 && (zt [1930065965260929,14033489993690544,15234960652263990,6404570420407345,15418468884767286,4156281461628938,6430908333122102,15229353643936897,5023538467046320,1905334312002054,13801209555594678,2492650873363888,5102851563413936,1900977054117296,15438157685723574,13610912459722760,15235303660883334,13748369462357009,4179108422708278,592689214742658,15200875782038966,6407000532987270,471135228342] 0 1140850688 0 2617245696 67108864 1342177280 134217728 3154116608 && (zt [13892793444868609,5026331742635446,15264646778523777,4568597617402384,3053807761632688,15208910673371152,1760233124273550,13581776199380401,1903718755429761,381953702563248,4744446392077744,438] 0 1140850688 134217728 2617245696 67108864 1342177280 _s6 3154116608 && zt [27762] 67108864 1140850688 0 2550136832 134217728 1342177280 _s6 3154116608)))))))=true:=rfl
set_option maxHeartbeats 9600000 in
lemma vf:(zt [432] 134217728 939524096 0 2415919104 _s6 1342177280 _s6 3221225472 && (zt [290409616540737,15440854422088722,14030232375463297,4179709839606838,4178220255216566,15229351410830774,14030783962443144,15229750268399670,6433251373096320,2323285387865478,13540949667376560,15414523977015734,1926471897607600,15207764901003702,15437167698645430,2490864173277360,801464550714416,13611320714789905,1930056412369334,15205163763174792,15200257388011958,637774974116272,15440444856665217,6838326918647171,7361359286] 0 1342177280 0 _s2 _s6 _s2 _s6 3221225472 && (zt [12864678132715650,14109953365336648,804174662691974,12852750532177282,11738740568621589,11613978133713256,2325311026123112,1416557692901952,11739834761959981,4704612705031530,12002658323170632,6134879565] 0 0 0 3221225472 _s6 _s2 _s6 SC && (zt [361] _s6 0 0 _s2 _s8 _s2 _s6 SC && (zt [11450922055409816,2298553587766805,12691161376450157,8187561749075777,8188527190115690,3842592757175621,2606741955816296,12011204301464438,319800055603309,1593923253067190,8170287794498261,482147084698949,14391894998615405,3838191804521322,761248913721965,11353055859757227,368174355979077,200704940999533,1497705] 0 671088640 _s6 _s2 134217728 1879048192 402653184 2952790016 && (zt [11928988930068632,11353396739224901,3108156392871149,12725599565786033,6096630574682968,13164272697251373,4985818870209195,5939124449487685,6089693553351528,1606503884741272,1445672799230635,11882056060842349,3695301038003757,12843237505946998,12737341528133698,1502285] 0 671088640 402653184 _s2 134217728 1879048192 _s8 2952790016 && (zt [12020227489571010,95156076468765,5548717257445421,23365] 0 _s6 _s6 2952790016 67108864 671088640 402653184 3758096384 && zt [13729138069479632,5548828416889670,11949515635851624,12842687865215509,11334157786700353,1605335389312365,3015574613449537,6872841523993413,12691119013997381,11716783135545857,12842654123595113,11446815043258945,6097390196251157,11457028293962600,8361073020686405,4621050922306368,5355563388275565,12865391615347565,12865223701997125,5] 0 671088640 _s6 2952790016 67108864 _s4 335544320 3355443200)))))))=true:=rfl
set_option maxHeartbeats 9600000 in
lemma vg:(zt [11457080427106512,11436751341389160,3837893739991365,761211694168896,6089991574018605,11439504744536616,11389335976989005,1042724248148546,1605467862371141,3857981570472469,12688750910036520,11738958537067329,1443295124689258,12865592823831082,3840603472583248,482523565294957,12867392656298192,12867061359419472,1605674020819152,12845391505950225,1606228659952322] 0 671088640 335544320 2952790016 67108864 _s4 402653184 3355443200 && (zt [23209] 67108864 _s6 _s6 2952790016 134217728 _s4 402653184 3758096384 && (zt [12690359415637656,4964134157716072,12282443823745640,12689095084298602,12691157340816232,11457848890787139,12678281349585451,11633219747369309,6094398214642509,1467373111122760,4550793563115629,1454178981552169,6830309806180973,12842687735976296,3838215462488770,6953698836881965,6089999580057960,83709678230376,11443834776367469,3857299082937389,12726345704965485,6109579867085320,11738956389587816,12691459827620357,388386904896] 0 402653184 402653184 2952790016 67108864 939524096 469762048 3489660928 && (zt [3842424259006616,15264052935560021,13164247988476746,3751783077959005,12013857238592109,12865465696442965,12688549969222187,6833264732754280,867108493100880,12691474154445672,12689303983399085,5372812643031658,856328030821184,11721181254308205,6089762272718957,3857135195313000,693290445123629,12852789585730093,11442413549980501,12704694769408533,8361074323806749,4810209972618602,12703599653378563,7519096922345835,15239618416253765,23213] 0 402653184 469762048 2952790016 67108864 939524096 _s8 3489660928 && (zt [1532744] 67108864 402653184 402653184 2952790016 134217728 939524096 _s8 3489660928 && (zt [1605885739323729] 134217728 _s6 _s6 _s2 _s6 1879048192 _s8 3758096384 && (zt [362] _s6 _s6 _s6 _s2 _s8 1879048192 _s8 3758096384 && zt [8341792113758537,112470853] _s8 0 0 0 _s4 SC _s8 SC)))))))=true:=rfl
set_option maxHeartbeats 9600000 in
lemma vh:(zt [12688751457390915,6124132874] 0 _s8 _s8 0 _s8 3758096384 _s4 1610612736 && (zt [14415195874463824,482210385144640,23401] 0 _s8 _s8 1610612736 _s6 _s2 805306368 2415919104 && (zt [12691118772113474,3857178087051585,94558760] 0 _s8 _s8 2415919104 67108864 1342177280 671088640 2818572288 && (zt [12304130642389530,4962443148579153,12761595744004941,11351745275122498,4964135376005971,6135650833] 0 _s8 _s8 2818572288 33554432 939524096 671088640 3221225472 && (zt [4612294143910417,853794088192837,6850624912282477,2452475333759213,12691121840247125,11552368113226091,11881919331619165,4810161203499525,12301521936352280,4528384492622357,12844131511864129,11342748421884737,3013051908673896,12851484093221736,1597982345955992,5971285795689709,12688751407672133,12794309311104080,12738784159781898,3860180525832725,1608175033962842] 33554432 _s8 _s8 2818572288 67108864 905969664 603979776 3187671040 && (zt [12845059306427600,12176928298767568,11389635559205701,11611578979221866,763752251677517,12690157015996269,1645771518039125,391961197419] 33554432 _s8 603979776 2818572288 67108864 905969664 671088640 3187671040 && (zt [12741533340291601,12851478900693520,23384] 67108864 _s8 _s8 2415919104 134217728 1342177280 671088640 3221225472 && zt [587870119219352,4985779151526725,1605865406126635,25088392354384] 0 _s8 671088640 2415919104 134217728 1342177280 805306368 3221225472)))))))=true:=rfl
set_option maxHeartbeats 9600000 in
lemma vi:(zt [6124130634] 134217728 _s8 _s8 2415919104 _s6 1342177280 805306368 3221225472 && (zt [7413831921226840,11552368559577925,365] 0 _s8 805306368 1610612736 _s6 _s2 _s4 3221225472 && (zt [12847842365722634,5] _s6 _s8 _s8 1610612736 _s8 _s2 _s4 3221225472 && (zt [13169796467576987,1497680] _s8 _s8 _s8 0 _s4 3758096384 _s4 3221225472 && (zt [3279643078927898,11359112666209130,373] _s4 0 0 0 _s2 SC _s4 SC && (zt [12667067197208192,13622305589386088,25126023649805] 0 0 _s4 0 _s2 SC _s2 SC && (zt [3849095685177498,15440631208719725,392683961782] _s2 0 0 0 SC SC _s2 SC && zt [5] 0 0 _s2 0 SC SC SC SC)))))))=true:=rfl
set_option maxRecDepth 2048 in set_option maxHeartbeats 600000 in
lemma qc3:z3 0 1 2 0 true 0 0 0 0 SC SC SC SC:=
 (qv (m:=_s2) ((qn (m:=_s2) ((qv (m:=_s4) ((qn (m:=_s4) ((qv (m:=_s8) ((qn (m:=_s8) ((qw (m:=_s2) (l (_a1 ve)) ((qg rfl (qv (m:=_s6) ((qn (m:=_s6) ((qw (m:=3221225472) ((qg rfl (zj (m:=1342177280) ((qg rfl (zj (m:=939524096) (l (_a1 (_a2 ve))) ((qn (m:=134217728) ((qg rfl (zj (m:=1140850688) ((qg rfl (qn (m:=67108864) ((qg rfl (qv (m:=134217728) (l (_a1 (_a2 (_a2 ve)))) (l (_a1 (_a2 (_a2 (_a2 ve)))))))) (l (_a1 (_a2 (_a2 (_a2 (_a2 ve))))))))) ((qg rfl (qn (m:=67108864) ((qg rfl (qv (m:=134217728) (l (_a1 (_a2 (_a2 (_a2 (_a2 (_a2 ve))))))) (l (_a1 (_a2 (_a2 (_a2 (_a2 (_a2 (_a2 ve))))))))))) (l (_a2 (_a2 (_a2 (_a2 (_a2 (_a2 (_a2 ve)))))))))))))) (l (_a1 vf))))))) (l (_a1 (_a2 vf)))))) (l (_a1 (_a2 (_a2 vf)))))) (l (_a1 (_a2 (_a2 (_a2 vf))))))) ((qg rfl (qn (m:=_s6) ((qn (m:=134217728) ((qw (m:=2952790016) ((qg rfl (qv (m:=402653184) (l (_a1 (_a2 (_a2 (_a2 (_a2 vf)))))) (l (_a1 (_a2 (_a2 (_a2 (_a2 (_a2 vf)))))))))) ((qg rfl (qv (m:=402653184) ((qn (m:=67108864) ((zj (m:=671088640) (l (_a1 (_a2 (_a2 (_a2 (_a2 (_a2 (_a2 vf)))))))) ((qg rfl (qv (m:=335544320) (l (_a2 (_a2 (_a2 (_a2 (_a2 (_a2 (_a2 vf)))))))) (l (_a1 vg))))))) (l (_a1 (_a2 vg))))) ((qg rfl (qn (m:=67108864) ((qv (m:=469762048) (l (_a1 (_a2 (_a2 vg)))) (l (_a1 (_a2 (_a2 (_a2 vg))))))) (l (_a1 (_a2 (_a2 (_a2 (_a2 vg)))))))))))))) (l (_a1 (_a2 (_a2 (_a2 (_a2 (_a2 vg))))))))) (l (_a1 (_a2 (_a2 (_a2 (_a2 (_a2 (_a2 vg)))))))))))))))) (l (_a2 (_a2 (_a2 (_a2 (_a2 (_a2 (_a2 vg)))))))))) ((qg rfl (qn (m:=_s8) ((qw (m:=1610612736) (l (_a1 vh)) ((qg rfl (qn (m:=_s6) ((qv (m:=805306368) ((qw (m:=2415919104) (l (_a1 (_a2 vh))) ((qg rfl (qn (m:=134217728) ((qv (m:=671088640) ((qn (m:=67108864) ((qw (m:=2818572288) (l (_a1 (_a2 (_a2 vh)))) ((qg rfl (qn (m:=33554432) (l (_a1 (_a2 (_a2 (_a2 vh))))) ((qg rfl (qv (m:=603979776) (l (_a1 (_a2 (_a2 (_a2 (_a2 vh)))))) (l (_a1 (_a2 (_a2 (_a2 (_a2 (_a2 vh))))))))))))))) (l (_a1 (_a2 (_a2 (_a2 (_a2 (_a2 (_a2 vh)))))))))) (l (_a2 (_a2 (_a2 (_a2 (_a2 (_a2 (_a2 vh)))))))))) (l (_a1 vi))))))) (l (_a1 (_a2 vi))))) (l (_a1 (_a2 (_a2 vi))))))))) (l (_a1 (_a2 (_a2 (_a2 vi)))))))))) (l (_a1 (_a2 (_a2 (_a2 (_a2 vi)))))))) (l (_a1 (_a2 (_a2 (_a2 (_a2 (_a2 vi))))))))) (l (_a1 (_a2 (_a2 (_a2 (_a2 (_a2 (_a2 vi)))))))))) (l (_a2 (_a2 (_a2 (_a2 (_a2 (_a2 (_a2 vi)))))))))
set_option maxHeartbeats 9600000 in
lemma vj:(z8 [12691120307937432,1713646589799664,11316428845389421,12848185340234571,6828866604948072,12703599870917481,12867396967521091,5] 0 0 0 0 _s2 SC _s8 _s8 && (z8 [12844316279281369,12865194038831939,4972899585536715,8361042189134661,12128277055590507,5959453636868781,12682669814351469,6956074971452061,12301900488907307,12690026028718661,11950984095238853,11634689978043241,12669475683946605,12303171345100893,11319280182416213,11365357089741354,12796714450074445,8363483539528298,6956160853481113,5546853310321512,1590793209567851,12691230196599656,8352282302579411,12726642736008041,365] _s2 _s8 0 0 3221225472 1342177280 _s6 _s6 && (z8 [5478672113677001,12668278390578024,8363467090998637,11354134166133569,4901465671240429,11657960152652427,12849792328588013,3297072084526685,12866327902239597,6109141838759499,23400] _s2 1342177280 0 0 3221225472 _s2 _s6 _s6 && (z8 [3336818916169370,15400410154326569,3842883176207555,4139464226827086,5364988441127990,15101314775077003,7172241412790194,12728884808868272,13714085753836427,15440466230681822,6] 3221225472 0 0 0 SC _s2 _s6 _s6 && (z8 [433] _s2 0 0 _s6 SC _s2 _s6 _s8 && (z8 [4139457093874714,15277937854540979,13617916890784670,8658867489095046,4155278686642608,3140669935216310,6420436448905133,14181421624812739,15380710669640950,15227882085496240,4742639086233523,12977960101567065,15229769182020634,1903721147752579,6125767332941914,1085018402941955,944908271183746,8667714584144713,13750029479144454,15229353184488653,8659068597595523,3042778688261552,7276432775122354,240826165245366,15411225338349494,7559174768049168,15437925856760712,28035] _s2 402653184 _s6 0 3087007744 1879048192 _s8 134217728 && (z8 [14310196865884186,6] _s2 402653184 _s6 134217728 3087007744 1879048192 _s8 _s6 && z8 [12728884808463898,14455428454487451,3161222813392286,6430136714169166,4076042911792529,5567298515624630,3334156104297585,4157286595617371,4055165377736118,8672262468691880,381694502296177,13010235857890486,14009108248718449,15418879081407374,11777282861816433,1903725779689717] 3087007744 0 _s6 0 4026531840 1879048192 _s8 _s6)))))))=true:=rfl
set_option maxHeartbeats 9600000 in
lemma vk:(z8 [1482113] _s2 0 _s6 _s6 4026531840 1879048192 _s8 _s8 && (z8 [13525141098347073,12678268463046710,5] 0 0 0 _s8 SC SC _s8 _s4 && (z8 [12707776195945667,15278110477583750,11721805481285206,2767340471160197,7208278877] 0 0 _s8 0 1879048192 3758096384 _s4 _s4 && (z8 [14401314345234587,6220614252586672,15414219096941489,6956405231936899,13607995398591408,5026020626730374,2771235045597587,12728761177398121,2774099740890544,1495149] 1879048192 0 _s8 0 2818572288 1879048192 805306368 _s8 && (z8 [15225351091827403,14209382563033846,12726345677991344,11741249490289373,6087833429579469,12689580823526213,8361044336761386,3838031182614731,11726958395558571,3857451554296941,15205584711047789,15207811375447438,1926368511728838,15412531778921142,13646097619447179,8682207858614704,15229356865162625,15414468215958914,6411667191326105,15272133676580230,3986473982684546,1753292956179566,111629238] 2818572288 0 _s8 0 3758096384 1879048192 805306368 _s8 && (z8 [7277859862767123,6198967165086770,14205774890396723,1769790762163086,1588361688714358,437] 1879048192 0 805306368 0 2684354560 1610612736 _s4 _s6 && (z8 [11725959911478873,1031185953545029,8249476466989942,6094192874281517,6094210392828741,15222956887550797,3737048320924266,6022829513685677,6111661381565253,7235723513464681,8344311009924811,3857187381554024,394533147155272,3857341988919853,11354150002595565,11646965303519981,11671115329360621,4901327786384197,4604119284934041,1903275936443443,698316637298870,3143968410788790,15213554605976630,12715773326748766,27253] 2684354560 0 805306368 0 3489660928 1610612736 _s4 _s6 && z8 [7199969609] 1879048192 0 805306368 _s6 3489660928 1610612736 _s4 _s8)))))))=true:=rfl
set_option maxHeartbeats 9600000 in
lemma vl:(z8 [1530456] 1879048192 0 _s8 _s8 3758096384 1879048192 _s4 _s4 && (z8 [2335764949338698,2774531973743030,390684867035499,114846534] 0 0 0 _s4 SC SC _s4 _s2 && (z8 [3052303113824779,114924979] 0 0 _s4 0 1610612736 3221225472 1610612736 _s8 && (z8 [13709706095550683,11739364062666121,5] 1744830464 0 _s4 0 2483027968 402653184 1610612736 _s8 && (z8 [12712099690418379,15224615080311657,8361079443602280,1903059666656104,12867406803668357,3842291796121243,1432241407185256,1605950738576237,12864386595854189,11380959407946397,7730581067357038,12846012397002114,7158757907314333,1584235027288424,11457007049628525,6148654842010125,768581850328450,11457128522221494,11323928276853077,3841058688744261,25088696538472] 2566914048 0 _s4 0 3221225472 25165824 1610612736 67108864 && (z8 [13709098246313499,3872116183323734,13709412811067752,1483940948267734,1586264400288310,12020640261013613,11547970511476656,12726341453927085,5] 2566914048 25165824 _s4 0 3221225472 50331648 1610612736 67108864 && (z8 [5] 2499805184 0 _s4 67108864 3221225472 50331648 1610612736 134217728 && z8 [3847028702810331,12848048574487066,11317834980447336,1537713295764205,12843993628192877,3857204501408810,12726509618780696,15224432141586632,8361073161196057,96111432] 2483027968 50331648 _s4 0 3221225472 100663296 1610612736 134217728)))))))=true:=rfl
set_option maxHeartbeats 9600000 in
lemma vm:(z8 [5] 2483027968 0 _s4 134217728 3221225472 100663296 1610612736 _s6 && (z8 [3857161556173531,6815438473636712,11671121677302633,4990706734441197,12280125079608643,11389646902035816,6088936163542701,12689305942891369,3857473533729288,23365] 2483027968 100663296 _s4 0 3221225472 201326592 1610612736 _s6 && (z8 [12672813209753179,12705205920387085,7235173195895467,904695228152680,12864401266083693,3851097291446785,12845389760977419,361] 2483027968 201326592 _s4 0 3221225472 402653184 1610612736 _s6 && (z8 [433] 2483027968 0 _s4 _s6 3221225472 402653184 1610612736 _s8 && (z8 [3899986904131227,8681968606176877,15244443861703286,12678280905392750,1867865931567245] 1610612736 402653184 _s4 0 3221225472 805306368 1610612736 _s8 && (z8 [1412723286389339,7361043829] 1610612736 805306368 _s4 0 3221225472 1610612736 1610612736 _s8 && (z8 [15108229979081289,114846273] 0 0 _s4 _s8 3221225472 3221225472 1610612736 _s4 && z8 [3840389949891267,3948816708154805,3137552181318569,12868913565316299,15214180457711261,15412324826274349,13611321827221864,13748734095027254,14311684097403926,15285249420749838,417131335975542,3191450810128265,14596418461603417,521089119218934,1925325578344374,14593732850182070,11283786417789518,7331867717] 0 0 1610612736 0 3221225472 3221225472 _s2 _s4)))))))=true:=rfl
set_option maxHeartbeats 3600000 in
lemma qc4:(z8 [1583895500202185,298395836612973,28086] 0 0 _s4 _s4 3221225472 3221225472 _s2 _s2 && (z8 [15380017062130264,4181855471099909,30088508408328] 0 0 0 _s2 SC SC _s2 SC && z8 [14943268478157515,8346195954406760,881354329054026,12845509125708653,13160952154578307,15427268806869864,1865448997533096,522091612957750,15413588190849545,12842392294026625,95852464] 0 0 _s2 0 SC SC SC SC))=true:=rfl
set_option maxRecDepth 2048 in set_option maxHeartbeats 600000 in
lemma qc5:z3 0 2 1 1 false 0 0 0 0 SC SC SC SC:= (qv (m:=_s2) ((qw (m:=_s2) ((qv (m:=_s4) ((qw (m:=_s4) ((qv (m:=_s8) ((qw (m:=_s8) ((qn (m:=_s2) (l (_a1 vj)) ((qg rfl (qv (m:=_s6) ((qw (m:=_s6) ((qn (m:=3221225472) ((qg rfl (zj (m:=1342177280) (l (_a1 (_a2 vj))) (l (_a1 (_a2 (_a2 vj))))))) (l (_a1 (_a2 (_a2 (_a2 vj))))))) (l (_a1 (_a2 (_a2 (_a2 (_a2 vj)))))))) ((qg rfl (qw (m:=_s6) ((qn (m:=3087007744) ((qg rfl (qw (m:=134217728) (l (_a1 (_a2 (_a2 (_a2 (_a2 (_a2 vj))))))) (l (_a1 (_a2 (_a2 (_a2 (_a2 (_a2 (_a2 vj))))))))))) (l (_a2 (_a2 (_a2 (_a2 (_a2 (_a2 (_a2 vj)))))))))) (l (_a1 vk)))))))))) (l (_a1 (_a2 vk))))) ((qg rfl (qn (m:=1879048192) (l (_a1 (_a2 (_a2 vk)))) ((qg rfl (qw (m:=_s8) ((qv (m:=805306368) ((qn (m:=2818572288) (l (_a1 (_a2 (_a2 (_a2 vk))))) (l (_a1 (_a2 (_a2 (_a2 (_a2 vk)))))))) ((qg rfl (qw (m:=_s6) ((qn (m:=2684354560) (l (_a1 (_a2 (_a2 (_a2 (_a2 (_a2 vk))))))) (l (_a1 (_a2 (_a2 (_a2 (_a2 (_a2 (_a2 vk)))))))))) (l (_a2 (_a2 (_a2 (_a2 (_a2 (_a2 (_a2 vk))))))))))))) (l (_a1 vl)))))))))) (l (_a1 (_a2 vl))))) ((qg rfl (qw (m:=_s4) ((qv (m:=1610612736) ((qw (m:=_s8) ((qn (m:=1610612736) (l (_a1 (_a2 (_a2 vl)))) ((qg rfl (zj (m:=805306368) ((zj (m:=402653184) ((qg rfl (qn (m:=2483027968) (l (_a1 (_a2 (_a2 (_a2 vl))))) ((qw (m:=_s6) ((zj (m:=201326592) ((zj (m:=100663296) ((qw (m:=134217728) ((zj (m:=50331648) ((qg rfl (qw (m:=67108864) ((qg rfl (zj (m:=25165824) (l (_a1 (_a2 (_a2 (_a2 (_a2 vl)))))) (l (_a1 (_a2 (_a2 (_a2 (_a2 (_a2 vl)))))))))) (l (_a1 (_a2 (_a2 (_a2 (_a2 (_a2 (_a2 vl))))))))))) (l (_a2 (_a2 (_a2 (_a2 (_a2 (_a2 (_a2 vl)))))))))) (l (_a1 vm)))) (l (_a1 (_a2 vm))))) (l (_a1 (_a2 (_a2 vm)))))) (l (_a1 (_a2 (_a2 (_a2 vm)))))))))) (l (_a1 (_a2 (_a2 (_a2 (_a2 vm)))))))) (l (_a1 (_a2 (_a2 (_a2 (_a2 (_a2 vm)))))))))))) (l (_a1 (_a2 (_a2 (_a2 (_a2 (_a2 (_a2 vm)))))))))) (l (_a2 (_a2 (_a2 (_a2 (_a2 (_a2 (_a2 vm)))))))))) (l (_a1 qc4))))))) (l (_a1 (_a2 qc4))))) (l (_a2 (_a2 qc4))))
set_option maxHeartbeats 600000 in
lemma qep:∀ (kU kV:ℕ) (R:Fin kU×Fin kV×O->G),qf R->qo qh qj z5 R<=x8:= jr (c_lo:=12/300) (c_hi:=225/300) (D_max:=294/100) (S_sup:=j6) (δ_marg:=k8) (B_0:=x8) (by norm_num) qdi qd5 v4 qd6 qd7 qd8 qej (by dsimp [k8];norm_num) qeb (fun p hp h0 h1 h2 h3=>ky (l qdy) p hp h0 h1 h2 h3 (by intro h;cases h)) (fun p hp h0 h1 h2 h3=>ky (l qdz) p hp h0 h1 h2 h3 (by intro h;cases h)) (fun p hp h0 h1 h2 h3 ho=>ky qc3 p hp h0 h1 h2 h3 (fun _=>ho)) (fun p hp h0 h1 h2 h3=>ky (l qd0) p hp h0 h1 h2 h3 (by intro h;cases h)) (fun p hp h0 h1 h2 h3=>ky qc5 p hp h0 h1 h2 h3 (by intro h;cases h))
def qds (f:Nat->Nat):Nat:=J (f 0) (f 1)
def qbp (f:Nat->Nat):Nat:=J (J (f 0) (f 1)) (f 2)
def qa9 (f:Nat->Nat):Nat:=J (J (J (f 0) (f 1)) (f 2)) (f 3)
lemma qas (n D:Nat) (hD:0<D) (z:n<=D) (r:n≠0->1<=_D (H n SC) D) : negMulLog ((n:G)/D)<= ((H n (qd (_D (H n SC) D)):Nat):G)/((D:G)*SC):=by
 have i:(0:G)<D:=Nat.cast_pos.mpr hD;have e:(0:G)<SC:=(by dsimp [SC];positivity);have j:∀ a b:Nat,_D a b=a/b:=fun _ _=>rfl
 have h:∀ a b:Nat,H a b=a*b:=fun _ _=>rfl
 by_cases hn0:n=0
 · subst hn0;simp [negMulLog]
 · have k:(0:G)<n:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0);have h0:1<=_D (H n SC) D:=r hn0
   have t:_D (H n SC) D<=SC:=by
    rw [j,h,Nat.div_le_iff_le_mul_add_pred hD];have:n*SC<=D*SC:=Nat.mul_le_mul_right SC z;omega
   have q:((_D (H n SC) D:Nat):G)/SC<=(n:G)/D:=by
    rw [div_le_div_iff₀ e i];have v:(_D (H n SC) D)*D<=n*SC:=Nat.div_mul_le_self (n*SC) D;exact_mod_cast v
   have x:=_ll (_dp (Nat.cast_pos.mpr (by omega)) e) q
   have h1:=zr (_D (H n SC) D) h0 t;have y:=_ml (_lt (neg_le_neg x) h1) (_dn (_lo k) (_lo i))
   have h2:negMulLog ((n:G)/D)=((n:G)/D)*(-log ((n:G)/D)):=by
    dsimp [negMulLog];ring
   rw [h2]
   have h3:((H n (qd (_D (H n SC) D)):Nat):G)/((D:G)*SC) = ((n:G)/D)*((qd (_D (H n SC) D):G)/SC):=by
    rw [h];push_cast;ring
   rw [h3];exact y
lemma qat (n D:Nat) (hD:0<D) (h4:n<=D) : ((H n (qi (_D (J (H n SC) (_S D 1)) D)):Nat):G)/((D:G)*SC)<= negMulLog ((n:G)/D):=by
 have e:(0:G)<D:=Nat.cast_pos.mpr hD;have j:(0:G)<SC:=(by dsimp [SC];positivity);have v:∀ a b:Nat,_D a b=a/b:=fun _ _=>rfl
 have k:∀ a b:Nat,H a b=a*b:=fun _ _=>rfl;have x:∀ a b:Nat,J a b=a+b:=fun _ _=>rfl;have y:∀ a b:Nat,_S a b=a-b:=fun _ _=>rfl
 by_cases hn0:n=0
 · subst hn0;simp [negMulLog]
 · have i:(0:G)<n:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0);set q:=_D (J (H n SC) (_S D 1)) D;have h:q=(n*SC+(D-1))/D:=rfl
   have h5:1<=q:=by
    rw [h,Nat.le_div_iff_mul_le hD];have g0:1<=n:=Nat.pos_of_ne_zero hn0;have h6:1<=n*SC:=(by dsimp [SC];nlinarith);omega
   have z:q<=SC:=by
    rw [h,Nat.div_le_iff_le_mul_add_pred hD];have:n*SC<=D*SC:=Nat.mul_le_mul_right SC h4;omega
   have r:(n:G)/D<=(q:G)/SC:=by
    rw [div_le_div_iff₀ e j]
    have h0:n*SC<=q*D:=by
     rw [h];have h1:=Nat.div_add_mod (n*SC+(D-1)) D;rw [Nat.mul_comm] at h1;have g1:=Nat.mod_lt (n*SC+(D-1)) hD;omega
    have t:((n*SC:Nat):G)<=((q*D:Nat):G):=Nat.cast_le.mpr h0;push_cast at t;linarith
   have h2:=_ll (_dp i e) r;have h7:=x7 q h5 z;have h3:=_ml (_lt h7 (neg_le_neg h2)) (_dn (_lo i) (_lo e))
   have h8:negMulLog ((n:G)/D)=((n:G)/D)*(-log ((n:G)/D)):=by
    dsimp [negMulLog];ring
   rw [h8]
   have h9:((H n (qi q):Nat):G)/((D:G)*SC) = ((n:G)/D)*((qi q:G)/SC):=by
    rw [k];push_cast;ring
   rw [h9];exact h3
lemma xz {α:Type*} [FT α] (f:α -> Nat) (D:Nat) (hD:0<D) (e:∀ a,f a<=D) (b:∀ a,f a≠0->1<=_D (H (f a) SC) D) : o (fun a=>(f a:G)/D)<= ((∑ a:α,H (f a) (qd (_D (H (f a) SC) D)):Nat):G)/((D:G)*SC):=by
 dsimp [o];rw [Nat.cast_sum,_sd];exact _sl (fun a _=>qas (f a) D hD (e a) (b a))
lemma km {α:Type*} [FT α] (f:α -> Nat) (D:Nat) (hD:0<D) (b:∀ a,f a<=D) : ((∑ a:α,H (f a) (qi (_D (J (H (f a) SC) (_S D 1)) D)):Nat):G)/((D:G)*SC)<= o (fun a=>(f a:G)/D):=by
 dsimp [o];rw [Nat.cast_sum,_sd];exact _sl (fun a _=>qat (f a) D hD (b a))
def wn (x:Nat):Nat:=if x=0 then 714764 else 142618
noncomputable def zg (x:O):G:=(wn x.1:G)/1000000
lemma qeo:qf zg:=by
 refine ⟨fun x=> by dsimp [zg];positivity,?_⟩
 rw [_f3];dsimp [zg,wn];norm_num
lemma qek:0<zg 0:=by dsimp [zg,wn];norm_num
lemma qel:0<zg 1:=by dsimp [zg,wn];norm_num
lemma qer:zg 1=zg 2:=by dsimp [zg,wn]
def qai (y:Nat):Nat:= J (J (H 714764 (q5 0 y)) (H 142618 (q5 1 y))) (H 142618 (q5 2 y))
lemma qc6 (y:O):qb qh zg y=(qai y.1:G)/300000000:=by
 dsimp [qb,zg,wn,qh,qai];rw [_f3]
 fin_cases y <;> dsimp [q5] <;> norm_num
lemma qea (z:O):qb qj zg z=(qai z.1:G)/300000000:=by
 dsimp [qb,zg,wn,qj,qai];rw [_f3]
 fin_cases z <;> dsimp [zz,q5] <;> norm_num
lemma jn (y:O) : ((qi (_D (J (H (qai y.1) SC) 299999999) 300000000):Nat):G)/SC<= -log (qb qh zg y)/\ -log (qb qh zg y)<= ((qd (_D (H (qai y.1) SC) 300000000):Nat):G)/SC:=by
 rw [qc6 y];have a:(0:G)<SC:=(by dsimp [SC];positivity);set n:=qai y.1
 have t:0<n:=(by fin_cases y <;> decide);have v:n<=300000000:=(by fin_cases y <;> decide);have k:1<=_D (H n SC) 300000000:=(by fin_cases y <;> decide);have i:_D (H n SC) 300000000<=SC:=(by fin_cases y <;> decide);have q:1<=_D (J (H n SC) 299999999) 300000000:=(by fin_cases y <;> decide);have j:_D (J (H n SC) 299999999) 300000000<=SC:=by fin_cases y <;> decide
 constructor
 · have r:(n:G)/300000000<=((_D (J (H n SC) 299999999) 300000000:Nat):G)/SC:=by
    rw [div_le_div_iff₀ (by norm_num) a]
    have e:n*SC<=(_D (J (H n SC) 299999999) 300000000)*300000000:=by
     fin_cases y <;> decide
    have b:((n*SC:Nat):G)<=(((_D (J (H n SC) 299999999) 300000000)*300000000:Nat):G):= Nat.cast_le.mpr e;push_cast at b;linarith
   have h:=_ll (by positivity) r
   exact _lt (x7 _ q j) (neg_le_neg h)
 · have r:((_D (H n SC) 300000000:Nat):G)/SC<=(n:G)/300000000:=by
    rw [div_le_div_iff₀ a (by norm_num)]
    have e:(_D (H n SC) 300000000)*300000000<=n*SC:=Nat.div_mul_le_self _ _;have b:(((_D (H n SC) 300000000)*300000000:Nat):G)<=((n*SC:Nat):G):= Nat.cast_le.mpr e;push_cast at b;linarith
   have h:=_ll (_dp (Nat.cast_pos.mpr (by omega)) a) r
   exact _lt (neg_le_neg h) (zr _ k i)
lemma qew :
  let qY_s:=qb qh zg
  let qZ_s:=qb qj zg
  let gx:O->G:=fun x=>
   -(1/2:G)*(∑ y:O,qh x y*log (qY_s y)) -
   (1/2:G)*(∑ y:O,qj x y*log (qZ_s y))-z5 x
  0<gx 1-gx 0:=by
 intro qY_s qZ_s gx
 have t:∀ y:O,qZ_s y=qY_s y:=fun y=> by
  dsimp [qY_s,qZ_s];rw [qea,qc6]
 have a:=jn 0
 have b:=jn 1
 have e:=jn 2
 have h:qi (_D (J (H (qai 0) SC) 299999999) 300000000)=4480221790:=rfl
 have i:qi (_D (J (H (qai 1) SC) 299999999) 300000000)=4861750409:=rfl
 have j:qi (_D (J (H (qai 2) SC) 299999999) 300000000)=4823918695:=rfl
 have k:qd (_D (H (qai 0) SC) 300000000)=4480221828:=rfl
 have q:qd (_D (H (qai 1) SC) 300000000)=4861750441:=rfl
 have r:qd (_D (H (qai 2) SC) 300000000)=4823918727:=rfl
 dsimp only [Fin.val_zero,Fin.val_one,Fin.val_two] at a b e
 rw [h,k] at a;rw [i,q] at b;rw [j,r] at e
 dsimp only [gx]
 simp_rw [t,_f3]
 dsimp only [qY_s,qh,qj,q5,zz,z5,SC] at a b e ⊢
 norm_num at a b e ⊢
 linarith
def qdj (i:Nat):Nat:=
 if i=1 then 1 else if i=2 then 2 else 0
def qec (i j:Nat):Nat:=
 if i=0/\j=0 then 0
 else if (i=0/\j=1)\/(i=0/\j=2)\/(i=1/\j=0)\/(i=2/\j=0) then 13
 else if (i=0/\j=3)\/(i=3/\j=0) then 7085
 else if (i=1/\j=1)\/(i=2/\j=2) then 170
 else if (i=1/\j=2)\/(i=2/\j=1) then 22997
 else if (i=1/\j=3)\/(i=2/\j=3)\/(i=3/\j=1)\/(i=3/\j=2) then 96001
 else 400431
def qem (idx:Nat):Nat:=
 if idx=0 then 474 else if idx=3 then 107661 else 23437
def ze (w u v:Nat):Nat×Nat:=
 if w=0 then
  let i:=J (H 2 (_D u 2)) (_D v 2)
  let j:=J (H 2 (Nat.mod u 2)) (Nat.mod v 2)
  (qdj i,qdj j)
 else
  let idx:=J (H 2 u) v
  (qdj idx,qdj idx)
def zk (w u v:Nat):Nat:=
 if w=0 then
  let i:=J (H 2 (_D u 2)) (_D v 2)
  let j:=J (H 2 (Nat.mod u 2)) (Nat.mod v 2)
  qec i j
 else
  if u<2/\v<2 then qem (J (H 2 u) v) else 0
noncomputable def za (t:I×E×E×(O×O)):G:=
 if (t.2.2.2.1.1,t.2.2.2.2.1)=ze t.1.1 t.2.1.1 t.2.2.1.1
 then (zk t.1.1 t.2.1.1 t.2.2.1.1:G)/1000000
 else 0
lemma kn (w u v:Nat):(ze w u v).1<3/\(ze w u v).2<3:=by
 dsimp [ze,qdj];split_ifs <;> omega
lemma jb (w:I) (u v:E) (g:O->O->G) : (∑ x:O×O,za (w,u,v,x)*g x.1 x.2) = ((zk w.1 u.1 v.1:G)/1000000) * g ⟨(ze w.1 u.1 v.1).1,(kn w.1 u.1 v.1).1⟩ ⟨(ze w.1 u.1 v.1).2,(kn w.1 u.1 v.1).2⟩:=by
 let b:O×O:=(⟨(ze w.1 u.1 v.1).1,(kn w.1 u.1 v.1).1⟩,
   ⟨(ze w.1 u.1 v.1).2,(kn w.1 u.1 v.1).2⟩)
 rw [_ss b]
 · dsimp [za,b];rw [if_pos rfl]
 · intro x _ hx
   have a:(x.1.1,x.2.1)≠ze w.1 u.1 v.1:=by
    intro heq;apply hx;apply Prod.ext <;> apply Fin.ext
    · exact congrArg Prod.fst heq
    · exact congrArg Prod.snd heq
   dsimp [za];rw [if_neg a,zero_mul]
 · exact _nu
lemma qet:qf za:=by
 refine ⟨fun t=> by dsimp [za];split_ifs <;> positivity,?_⟩
 rw [_sp];simp_rw [_sp]
 have a:∀ (w:I) (u v:E),(∑ x1:O,∑ x2:O,za (w,u,v,(x1,x2)))=(zk w.1 u.1 v.1:G)/1000000:=fun w u v=> by
  have:=jb w u v (fun _ _=>1);rw [_sp] at this;simpa using this
 simp_rw [a,← _sd]
 have e:(∑ w:I,∑ u:E,∑ v:E,zk w.1 u.1 v.1)=1000000:=by
  simp only [_f2,_f4];rfl
 have b:(∑ w:I,∑ u:E,∑ v:E,(zk w.1 u.1 v.1:G))=1000000:=by
  exact_mod_cast e
 rw [b];norm_num
lemma qeu:push (fun t=>t.2.2.2.1) za=zg:=by
 funext x0;dsimp [push];rw [_sp];simp_rw [_sp]
 have b:∀ (w:I) (u v:E),(∑ x1:O,∑ x2:O,if x1=x0 then za (w,u,v,(x1,x2)) else 0) = ((if (ze w.1 u.1 v.1).1=x0.1 then zk w.1 u.1 v.1 else 0:Nat):G)/1000000:=fun w u v=> by
   have:=jb w u v (fun x1 _=> if x1=x0 then 1 else 0);rw [_sp] at this;have k:(∑ x1:O,∑ x2:O,if x1=x0 then za (w,u,v,(x1,x2)) else 0) = ∑ x1:O,∑ x2:O,za (w,u,v,(x1,x2))*(if x1=x0 then 1 else 0):= _sr (fun _ _=>_sr (fun _ _=> by split_ifs <;> ring))
   rw [k,this]
   by_cases h:(ze w.1 u.1 v.1).1=x0.1
   · have j:(⟨(ze w.1 u.1 v.1).1,(kn w.1 u.1 v.1).1⟩:O)=x0:=Fin.ext h;rw [if_pos j,if_pos h,_mo]
   · have j:(⟨(ze w.1 u.1 v.1).1,(kn w.1 u.1 v.1).1⟩:O)≠x0:=fun heq=>h (congrArg Fin.val heq);rw [if_neg j,if_neg h];simp
 have a:(∑ w:I,∑ u:E,∑ v:E,∑ x1:O,∑ x2:O,
     if x1=x0 then za (w,u,v,(x1,x2)) else 0) =
     (∑ w:I,∑ u:E,∑ v:E,((if (ze w.1 u.1 v.1).1=x0.1 then zk w.1 u.1 v.1 else 0:Nat):G))/1000000:=by
   rw [_sd];refine _sr (fun w _=>?_)
   rw [_sd];refine _sr (fun u _=>?_)
   rw [_sd];refine _sr (fun v _=>?_)
   convert b w u v
 trans ((∑ w:I,∑ u:E,∑ v:E,((if (ze w.1 u.1 v.1).1=x0.1 then zk w.1 u.1 v.1 else 0:Nat):G))/1000000)
 · convert a
 have i:(∑ w:I,∑ u:E,∑ v:E,if (ze w.1 u.1 v.1).1=x0.1 then zk w.1 u.1 v.1 else 0)=wn x0.1:=by
   fin_cases x0 <;> (simp only [_f2,_f4];rfl)
 have e:(∑ w:I,∑ u:E,∑ v:E,((if (ze w.1 u.1 v.1).1=x0.1 then zk w.1 u.1 v.1 else 0:Nat):G))=wn x0.1:=by
   exact_mod_cast i
 rw [e];rfl
lemma qev:push (fun t=>t.2.2.2.2) za=zg:=by
 funext x0;dsimp [push];rw [_sp];simp_rw [_sp]
 have b:∀ (w:I) (u v:E),(∑ x1:O,∑ x2:O,if x2=x0 then za (w,u,v,(x1,x2)) else 0) = ((if (ze w.1 u.1 v.1).2=x0.1 then zk w.1 u.1 v.1 else 0:Nat):G)/1000000:=fun w u v=> by
   have:=jb w u v (fun _ x2=> if x2=x0 then 1 else 0);rw [_sp] at this;have k:(∑ x1:O,∑ x2:O,if x2=x0 then za (w,u,v,(x1,x2)) else 0) = ∑ x1:O,∑ x2:O,za (w,u,v,(x1,x2))*(if x2=x0 then 1 else 0):= _sr (fun _ _=>_sr (fun _ _=> by split_ifs <;> ring))
   rw [k,this]
   by_cases h:(ze w.1 u.1 v.1).2=x0.1
   · have j:(⟨(ze w.1 u.1 v.1).2,(kn w.1 u.1 v.1).2⟩:O)=x0:=Fin.ext h;rw [if_pos j,if_pos h,_mo]
   · have j:(⟨(ze w.1 u.1 v.1).2,(kn w.1 u.1 v.1).2⟩:O)≠x0:=fun heq=>h (congrArg Fin.val heq);rw [if_neg j,if_neg h];simp
 have a:(∑ w:I,∑ u:E,∑ v:E,∑ x1:O,∑ x2:O,
     if x2=x0 then za (w,u,v,(x1,x2)) else 0) =
     (∑ w:I,∑ u:E,∑ v:E,((if (ze w.1 u.1 v.1).2=x0.1 then zk w.1 u.1 v.1 else 0:Nat):G))/1000000:=by
   rw [_sd];refine _sr (fun w _=>?_)
   rw [_sd];refine _sr (fun u _=>?_)
   rw [_sd];refine _sr (fun v _=>?_)
   convert b w u v
 trans ((∑ w:I,∑ u:E,∑ v:E,((if (ze w.1 u.1 v.1).2=x0.1 then zk w.1 u.1 v.1 else 0:Nat):G))/1000000)
 · convert a
 have i:(∑ w:I,∑ u:E,∑ v:E,if (ze w.1 u.1 v.1).2=x0.1 then zk w.1 u.1 v.1 else 0)=wn x0.1:=by
   fin_cases x0 <;> (simp only [_f2,_f4];rfl)
 have e:(∑ w:I,∑ u:E,∑ v:E,((if (ze w.1 u.1 v.1).2=x0.1 then zk w.1 u.1 v.1 else 0:Nat):G))=wn x0.1:=by
   exact_mod_cast i
 rw [e];rfl
def D2:Nat:=90000000000
def qcj (w u v y1 y2:Nat):Nat:=
 let m:=ze w u v
 H (zk w u v) (H (q5 m.1 y1) (q5 m.2 y2))
def qbq (w u v z1 z2:Nat):Nat:=
 let m:=ze w u v
 H (zk w u v) (H (zz m.1 z1) (zz m.2 z2))
def qd1 (y1 y2:Nat):Nat:=qds (fun w=>qa9 (fun u=>qa9 (fun v=>qcj w u v y1 y2)))
def qd2 (z1 z2:Nat):Nat:=qds (fun w=>qa9 (fun u=>qa9 (fun v=>qbq w u v z1 z2)))
def qcu (w y1 y2:Nat):Nat:=qa9 (fun u=>qa9 (fun v=>qcj w u v y1 y2))
def qcv (w z1 z2:Nat):Nat:=qa9 (fun u=>qa9 (fun v=>qbq w u v z1 z2))
def qbr (w u y1 y2:Nat):Nat:=qa9 (fun v=>qcj w u v y1 y2)
def qbs (w v z1 z2:Nat):Nat:=qa9 (fun u=>qbq w u v z1 z2)
lemma wq (x:O×O) (y:O×O) : (∑ z:O×O,qm kg x (y,z))=qh x.1 y.1*qh x.2 y.2:=by
 dsimp [qm];rw [_sp]
 have a:∀ z1:O,(∑ z2:O,kg x.1 (y.1,z1)*kg x.2 (y.2,z2)) = kg x.1 (y.1,z1)*qh x.2 y.2:=fun z1=> by
  rw [← _ms,← qd3]
 simp_rw [a,← _sm,← qd3]
lemma kv (x:O×O) (z:O×O) : (∑ y:O×O,qm kg x (y,z))=qj x.1 z.1*qj x.2 z.2:=by
 dsimp [qm];rw [_sp]
 have a:∀ y1:O,(∑ y2:O,kg x.1 (y1,z.1)*kg x.2 (y2,z.2)) = kg x.1 (y1,z.1)*qj x.2 z.2:=fun y1=> by
  rw [← _ms,← qd4]
 simp_rw [a,← _sm,← qd4]
lemma qap (x:O×O) : (∑ yz:(O×O)×(O×O),qm kg x yz)=1:=by
 rw [_sp];simp_rw [wq];rw [_sp];simp_rw [← _ms,v4,_mo];exact v4 x.1
lemma jc {γ:Type*} [FT γ] (j2:(I×E×E×(O×O))×((O×O)×(O×O))->G) (a:j2=fun z=>za z.1*qm kg z.1.2.2.2 z.2) (f:I×E×E×(O×O)->γ) : push (fun z=>f z.1) j2=push f za:=by
 subst a;funext c;dsimp [push];rw [_sp]
 refine _sr (fun t _=>?_)
 by_cases h:f t=c
 · simp_rw [if_pos h,← _ms,qap,_mo]
 · simp_rw [if_neg h,_scz]
lemma qb4 :
   let j2:(I×E×E×(O×O))×((O×O)×(O×O))->G:=
    fun z=>za z.1*qm kg z.1.2.2.2 z.2
   let IUV_W:=zl (push (fun t=>(t.2.1,t.2.2.1,t.1)) za)
   let L0:=z9 (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) j2) +
       zl (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) j2)-IUV_W
   let L1:=zl (push (fun z=>(z.1.2.1,z.2.1,z.1.1)) j2) +
       z9 (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) j2)-IUV_W
   L0=o (push (fun z=>z.2.1) j2)+o (push (fun z=>(z.2.2,z.1.1)) j2) +o (push (fun t=>(t.2.1,t.2.2.1,t.1)) za) -o (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) j2) -o (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) j2)/\
   L1=o (push (fun z=>z.2.2) j2)+o (push (fun z=>(z.2.1,z.1.1)) j2) +o (push (fun t=>(t.2.1,t.2.2.1,t.1)) za) -o (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) j2) -o (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) j2):=by
 intro j2 IUV_W L0 L1
 have h:o (push (fun t:I×E×E×(O×O)=>(t.1,t.2.1)) za) = o (push (fun t:I×E×E×(O×O)=>(t.2.1,t.1)) za):=by
   have:=qa (_epc (E) (I)) (push (fun t=>(t.2.1,t.1)) za)
   rw [T] at this;exact this
 have i:o (push (fun t:I×E×E×(O×O)=>(t.1,t.2.2.1)) za) = o (push (fun t:I×E×E×(O×O)=>(t.2.2.1,t.1)) za):=by
   have:=qa (_epc (E) (I)) (push (fun t=>(t.2.2.1,t.1)) za)
   rw [T] at this;exact this
 have a:o (push (fun z=>(z.1.2.1,z.2.1,z.1.1)) j2) = o (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) j2):=by
   let e:((I×E)×(O×O)) ≃ (E×(O×O)×I):=
    { toFun:=fun t=>(t.1.2,t.2,t.1.1),invFun:=fun t=>((t.2.2,t.1),t.2.1),
      left_inv:=fun _=>rfl,right_inv:=fun _=>rfl }
   have:=qa e (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) j2)
   rw [T] at this;exact this
 have b:o (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) j2) = o (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) j2):=by
   let e:(E×(O×O)×I) ≃ ((I×E)×(O×O)):=
    { toFun:=fun t=>((t.2.2,t.1),t.2.1),invFun:=fun t=>(t.1.2,t.2,t.1.1),
      left_inv:=fun _=>rfl,right_inv:=fun _=>rfl }
   have:=qa e (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) j2)
   rw [T] at this;exact this
 constructor
 · dsimp only [L0,IUV_W,z9,zl];simp only [T,Function.comp_def];rw [jc j2 rfl (fun t=>(t.1,t.2.1)),jc j2 rfl (fun t=>(t.2.2.1,t.1)),jc j2 rfl (fun t=>t.1),h];ring
 · dsimp only [L1,IUV_W,z9,zl];simp only [T,Function.comp_def];rw [jc j2 rfl (fun t=>(t.2.1,t.1)),jc j2 rfl (fun t=>(t.1,t.2.2.1)),jc j2 rfl (fun t=>t.1),i,a,b];ring
lemma qdk (x1 x2 y1 y2:O) : qh x1 y1*qh x2 y2=((H (q5 x1.1 y1.1) (q5 x2.1 y2.1):Nat):G)/90000:=by
 dsimp [qh];push_cast;ring
lemma qdl (x1 x2 z1 z2:O) : qj x1 z1*qj x2 z2=((H (zz x1.1 z1.1) (zz x2.1 z2.1):Nat):G)/90000:=by
 dsimp [qj];push_cast;ring
lemma qax (w:I) (u v:E) (y:O×O) : (∑ x:O×O,za (w,u,v,x)*(qh x.1 y.1*qh x.2 y.2)) = (qcj w.1 u.1 v.1 y.1.1 y.2.1:G)/D2:=by
 rw [jb w u v (fun x1 x2=>qh x1 y.1*qh x2 y.2),qdk];dsimp only [qcj,D2];have:H (zk w.1 u.1 v.1) (H (q5 (ze w.1 u.1 v.1).1 y.1.1) (q5 (ze w.1 u.1 v.1).2 y.2.1)) = zk w.1 u.1 v.1*H (q5 (ze w.1 u.1 v.1).1 y.1.1) (q5 (ze w.1 u.1 v.1).2 y.2.1):=rfl;rw [this];push_cast;ring
lemma qay (w:I) (u v:E) (z:O×O) : (∑ x:O×O,za (w,u,v,x)*(qj x.1 z.1*qj x.2 z.2)) = (qbq w.1 u.1 v.1 z.1.1 z.2.1:G)/D2:=by
 rw [jb w u v (fun x1 x2=>qj x1 z.1*qj x2 z.2),qdl];dsimp only [qbq,D2];have:H (zk w.1 u.1 v.1) (H (zz (ze w.1 u.1 v.1).1 z.1.1) (zz (ze w.1 u.1 v.1).2 z.2.1)) = zk w.1 u.1 v.1*H (zz (ze w.1 u.1 v.1).1 z.1.1) (zz (ze w.1 u.1 v.1).2 z.2.1):=rfl;rw [this];push_cast;ring
lemma qdm (f:I->E->E->O×O->G) : (∑ t:I×E×E×(O×O),f t.1 t.2.1 t.2.2.1 t.2.2.2) = ∑ w:I,∑ u:E,∑ v:E,∑ x:O×O,f w u v x:=by
 rw [_sp];refine _sr (fun w _=>?_)
 rw [_sp];refine _sr (fun u _=>?_)
 rw [_sp]
lemma qdw (f:E->E->O×O->G) : (∑ t:E×E×(O×O),f t.1 t.2.1 t.2.2) = ∑ u:E,∑ v:E,∑ x:O×O,f u v x:=by
 rw [_sp];refine _sr (fun u _=>?_)
 rw [_sp]
lemma qdt : push (fun z:(I×E×E×(O×O))×((O×O)×(O×O))=>z.2.1) (fun z=>za z.1*qm kg z.1.2.2.2 z.2) = fun y=>(qd1 y.1.1 y.2.1:G)/D2:=by
 funext y0;dsimp [push];rw [_sp]
 have a:∀ t:I×E×E×(O×O),(∑ yz:(O×O)×(O×O),if yz.1=y0 then za t*qm kg t.2.2.2 yz else 0) = za t*(qh t.2.2.2.1 y0.1*qh t.2.2.2.2 y0.2):=fun t=> by
  rw [_sp,_ss y0]
  · simp only [↓reduceIte,← _ms,wq]
  · intro y _ hy;simp [hy]
  · exact _nu
 simp_rw [a];rw [qdm (fun w u v x=>za (w,u,v,x)*(qh x.1 y0.1*qh x.2 y0.2))];simp_rw [qax,← _sd]
 have b:(∑ w:I,∑ u:E,∑ v:E,qcj w.1 u.1 v.1 y0.1.1 y0.2.1)=qd1 y0.1.1 y0.2.1:=by
  simp only [_f2,_f4];rfl
 rw [show (∑ w:I,∑ u:E,∑ v:E,(qcj w.1 u.1 v.1 y0.1.1 y0.2.1:G))=(qd1 y0.1.1 y0.2.1:G) by exact_mod_cast b]
lemma qdu : push (fun z:(I×E×E×(O×O))×((O×O)×(O×O))=>z.2.2) (fun z=>za z.1*qm kg z.1.2.2.2 z.2) = fun z=>(qd2 z.1.1 z.2.1:G)/D2:=by
 funext z0;dsimp [push];rw [_sp]
 have a:∀ t:I×E×E×(O×O),(∑ yz:(O×O)×(O×O),if yz.2=z0 then za t*qm kg t.2.2.2 yz else 0) = za t*(qj t.2.2.2.1 z0.1*qj t.2.2.2.2 z0.2):=fun t=> by
  rw [_sp,_cm,_ss z0]
  · simp only [↓reduceIte,← _ms,kv]
  · intro z _ hz;simp [hz]
  · exact _nu
 simp_rw [a];rw [qdm (fun w u v x=>za (w,u,v,x)*(qj x.1 z0.1*qj x.2 z0.2))];simp_rw [qay,← _sd]
 have b:(∑ w:I,∑ u:E,∑ v:E,qbq w.1 u.1 v.1 z0.1.1 z0.2.1)=qd2 z0.1.1 z0.2.1:=by
  simp only [_f2,_f4];rfl
 rw [show (∑ w:I,∑ u:E,∑ v:E,(qbq w.1 u.1 v.1 z0.1.1 z0.2.1:G))=(qd2 z0.1.1 z0.2.1:G) by exact_mod_cast b]
lemma qdn : push (fun z:(I×E×E×(O×O))×((O×O)×(O×O))=>(z.2.1,z.1.1)) (fun z=>za z.1*qm kg z.1.2.2.2 z.2) = fun yw=>(qcu yw.2.1 yw.1.1.1 yw.1.2.1:G)/D2:=by
 funext ⟨y0,w0⟩;dsimp [push];rw [_sp]
 have a:∀ t:I×E×E×(O×O),(∑ yz:(O×O)×(O×O),if (yz.1,t.1)=(y0,w0) then za t*qm kg t.2.2.2 yz else 0) =
     if t.1=w0 then za t*(qh t.2.2.2.1 y0.1*qh t.2.2.2.2 y0.2) else 0:=fun t=> by
   by_cases hw:t.1=w0
   · rw [if_pos hw,_sp,_ss y0]
     · simp only [hw,↓reduceIte,← _ms,wq]
     · intro y _ hy;simp [hy]
     · exact _nu
   · rw [if_neg hw];refine _sz (fun _ _=> by simp [hw])
 simp_rw [a];rw [_sp,_ss w0]
 · simp only [↓reduceIte];rw [qdw (fun u v x=>za (w0,u,v,x)*(qh x.1 y0.1*qh x.2 y0.2))];simp_rw [qax,← _sd]
   have b:(∑ u:E,∑ v:E,qcj w0.1 u.1 v.1 y0.1.1 y0.2.1)=qcu w0.1 y0.1.1 y0.2.1:=by
     simp only [_f4];rfl
   rw [show (∑ u:E,∑ v:E,(qcj w0.1 u.1 v.1 y0.1.1 y0.2.1:G))=(qcu w0.1 y0.1.1 y0.2.1:G) by exact_mod_cast b]
 · intro w _ hw;refine _sz (fun _ _=> by simp [hw])
 · exact _nu
lemma qdo : push (fun z:(I×E×E×(O×O))×((O×O)×(O×O))=>(z.2.2,z.1.1)) (fun z=>za z.1*qm kg z.1.2.2.2 z.2) = fun zw=>(qcv zw.2.1 zw.1.1.1 zw.1.2.1:G)/D2:=by
 funext ⟨z0,w0⟩;dsimp [push];rw [_sp]
 have a:∀ t:I×E×E×(O×O),(∑ yz:(O×O)×(O×O),if (yz.2,t.1)=(z0,w0) then za t*qm kg t.2.2.2 yz else 0) =
     if t.1=w0 then za t*(qj t.2.2.2.1 z0.1*qj t.2.2.2.2 z0.2) else 0:=fun t=> by
   by_cases hw:t.1=w0
   · rw [if_pos hw,_sp,_cm,_ss z0]
     · simp only [hw,↓reduceIte,← _ms,kv]
     · intro z _ hz;simp [hz]
     · exact _nu
   · rw [if_neg hw];refine _sz (fun _ _=> by simp [hw])
 simp_rw [a];rw [_sp,_ss w0]
 · simp only [↓reduceIte];rw [qdw (fun u v x=>za (w0,u,v,x)*(qj x.1 z0.1*qj x.2 z0.2))];simp_rw [qay,← _sd]
   have b:(∑ u:E,∑ v:E,qbq w0.1 u.1 v.1 z0.1.1 z0.2.1)=qcv w0.1 z0.1.1 z0.2.1:=by
     simp only [_f4];rfl
   rw [show (∑ u:E,∑ v:E,(qbq w0.1 u.1 v.1 z0.1.1 z0.2.1:G))=(qcv w0.1 z0.1.1 z0.2.1:G) by exact_mod_cast b]
 · intro w _ hw;refine _sz (fun _ _=> by simp [hw])
 · exact _nu
lemma qc7 : push (fun z:(I×E×E×(O×O))×((O×O)×(O×O))=>((z.1.1,z.1.2.1),z.2.1)) (fun z=>za z.1*qm kg z.1.2.2.2 z.2) = fun wuy=>(qbr wuy.1.1.1 wuy.1.2.1 wuy.2.1.1 wuy.2.2.1:G)/D2:=by
 funext ⟨⟨w0,u0⟩,y0⟩;dsimp [push];rw [_sp]
 have a:∀ t:I×E×E×(O×O),(∑ yz:(O×O)×(O×O),if ((t.1,t.2.1),yz.1)=((w0,u0),y0) then za t*qm kg t.2.2.2 yz else 0) =
     if t.1=w0/\t.2.1=u0 then za t*(qh t.2.2.2.1 y0.1*qh t.2.2.2.2 y0.2) else 0:=fun t=> by
   by_cases hwu:t.1=w0/\t.2.1=u0
   · rw [if_pos hwu,_sp,_ss y0]
     · simp only [hwu.1,hwu.2,↓reduceIte,← _ms,wq]
     · intro y _ hy;simp [hy]
     · exact _nu
   · rw [if_neg hwu];refine _sz (fun _ _=> by simp [Prod.mk.injEq];intro a h2;exact _ab ⟨a,h2⟩ hwu)
 simp_rw [a];rw [_sp,_ss w0]
 · rw [_sp,_ss u0]
   · rw [_sp];simp only [and_self,↓reduceIte,qax,← _sd]
     have b:(∑ v:E,qcj w0.1 u0.1 v.1 y0.1.1 y0.2.1)=qbr w0.1 u0.1 y0.1.1 y0.2.1:=by
       simp only [_f4];rfl
     rw [show (∑ v:E,(qcj w0.1 u0.1 v.1 y0.1.1 y0.2.1:G))=(qbr w0.1 u0.1 y0.1.1 y0.2.1:G) by exact_mod_cast b]
   · intro u _ hu;refine _sz (fun _ _=> by simp [hu])
   · exact _nu
 · intro w _ hw;refine _sz (fun _ _=> by simp [hw])
 · exact _nu
lemma qc8 : push (fun z:(I×E×E×(O×O))×((O×O)×(O×O))=>(z.1.2.2.1,z.2.2,z.1.1)) (fun z=>za z.1*qm kg z.1.2.2.2 z.2) = fun vzw=>(qbs vzw.2.2.1 vzw.1.1 vzw.2.1.1.1 vzw.2.1.2.1:G)/D2:=by
 funext ⟨v0,z0,w0⟩;dsimp [push];rw [_sp]
 have b:∀ t:I×E×E×(O×O),(∑ yz:(O×O)×(O×O),if (t.2.2.1,yz.2,t.1)=(v0,z0,w0) then za t*qm kg t.2.2.2 yz else 0) =
     if t.1=w0/\t.2.2.1=v0 then za t*(qj t.2.2.2.1 z0.1*qj t.2.2.2.2 z0.2) else 0:=fun t=> by
   by_cases hwv:t.1=w0/\t.2.2.1=v0
   · rw [if_pos hwv,_sp,_cm,_ss z0]
     · simp only [hwv.1,hwv.2,↓reduceIte,← _ms,kv]
     · intro z _ hz;simp [hz]
     · exact _nu
   · rw [if_neg hwv];refine _sz (fun _ _=> by simp [Prod.mk.injEq];intro b _ e;exact _ab ⟨e,b⟩ hwv)
 simp_rw [b];rw [_sp,_ss w0]
 · rw [_sp]
   have e:∀ u:E,(∑ vx:E×(O×O),if w0=w0/\vx.1=v0 then za (w0,u,vx.1,vx.2)*(qj vx.2.1 z0.1*qj vx.2.2 z0.2) else 0) = (qbq w0.1 u.1 v0.1 z0.1.1 z0.2.1:G)/D2:=fun u=> by
     rw [_sp,_ss v0]
     · simp only [and_self,↓reduceIte];exact qay w0 u v0 z0
     · intro v _ hv;refine _sz (fun _ _=> by simp [hv])
     · exact _nu
   have a:(∑ u:E,∑ vx:E×(O×O),
       if w0=w0/\vx.1=v0 then za (w0,u,vx.1,vx.2)*(qj vx.2.1 z0.1*qj vx.2.2 z0.2) else 0) =
       (∑ u:E,(qbq w0.1 u.1 v0.1 z0.1.1 z0.2.1:G))/D2:=by
     rw [_sd];refine _sr (fun u _=>?_);convert e u
   rw [a]
   have h:(∑ u:E,qbq w0.1 u.1 v0.1 z0.1.1 z0.2.1)=qbs w0.1 v0.1 z0.1.1 z0.2.1:=by
     simp only [_f4];rfl
   rw [show (∑ u:E,(qbq w0.1 u.1 v0.1 z0.1.1 z0.2.1:G))=(qbs w0.1 v0.1 z0.1.1 z0.2.1:G) by exact_mod_cast h]
 · intro w _ hw;refine _sz (fun _ _=> by simp [hw])
 · exact _nu
lemma qdp : push (fun t:I×E×E×(O×O)=>(t.2.1,t.2.2.1,t.1)) za = fun uvw=>(zk uvw.2.2.1 uvw.1.1 uvw.2.1.1:G)/1000000:=by
 funext ⟨u0,v0,w0⟩;dsimp [push];rw [_sp,_ss w0]
 · rw [_sp,_ss u0]
   · rw [_sp,_ss v0]
     · simp only [↓reduceIte];have:=jb w0 u0 v0 (fun _ _=>1)
       simpa using this
     · intro v _ hv;refine _sz (fun _ _=> by simp [hv])
     · exact _nu
   · intro u _ hu;refine _sz (fun _ _=> by simp [hu])
   · exact _nu
 · intro w _ hw;refine _sz (fun _ _=> by simp [hw])
 · exact _nu
def j3 (v D:Nat):Nat:=H v (qd (_D (H v SC) D))
def z6 (v D:Nat):Nat:=H v (qi (_D (J (H v SC) (_S D 1)) D))
def qb9:Nat:=qbp (fun y=>j3 (qai y) 300000000)
def qc9:Nat:=qbp (fun y1=>qbp (fun y2=>z6 (qd1 y1 y2) D2))
def qda:Nat:=qbp (fun z1=>qbp (fun z2=>z6 (qd2 z1 z2) D2))
def qck:Nat:=qbp (fun y1=>qbp (fun y2=>qds (fun w=>z6 (qcu w y1 y2) D2)))
def qcl:Nat:=qbp (fun z1=>qbp (fun z2=>qds (fun w=>z6 (qcv w z1 z2) D2)))
def qcm:Nat:=qa9 (fun u=>qa9 (fun v=>qds (fun w=>z6 (zk w u v) 1000000)))
def qbt:Nat:=qds (fun w=>qa9 (fun u=>qbp (fun y1=>qbp (fun y2=>j3 (qbr w u y1 y2) D2))))
def qbu:Nat:=qa9 (fun v=>qbp (fun z1=>qbp (fun z2=>qds (fun w=>j3 (qbs w v z1 z2) D2))))
lemma qes :
  let j2:(I×E×E×(O×O))×((O×O)×(O×O))->G:=
   fun z=>za z.1*qm kg z.1.2.2.2 z.2
  let IUV_W:=zl (push (fun t=>(t.2.1,t.2.2.1,t.1)) za)
  let L0:=z9 (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) j2) +
    zl (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) j2)-IUV_W
  let L1:=zl (push (fun z=>(z.1.2.1,z.2.1,z.1.1)) j2) +
    z9 (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) j2)-IUV_W
  2*kc qh qj z5 x8 zg < min L0 L1:=by
 intro j2 IUV_W L0 L1
 obtain ⟨g0,g1⟩:=qb4
 dsimp only [j2,IUV_W,L0,L1] at g0 g1 ⊢
 have g4:o (qb qh zg)<=(qb9:G)/((300000000:G)*SC):=by
  have g2:qb qh zg=fun y=>(qai y.1:G)/300000000:=funext qc6
  rw [g2]
  have h:=xz (fun y:O=>qai y.1) 300000000 (by omega) (fun y=> by fin_cases y <;> decide) (fun y _=> by fin_cases y <;> decide)
  have a:(∑ y:O,H (qai y.1) (qd (_D (H (qai y.1) SC) 300000000)))=qb9:=by
   simp only [_f3];rfl
  rw [a] at h;exact_mod_cast h
 have h9:o (qb qj zg)=o (qb qh zg):=by
  congr 1;funext y;rw [qea,qc6]
 have g3:∑ x:O,zg x*z5 x=-(1311229892:G)/12500000000:=by
  rw [_f3];dsimp [zg,wn,z5];norm_num
 have h5:kc qh qj z5 x8 zg<=(qb9:G)/((300000000:G)*SC)+x8+1311229892/12500000000:=by
  dsimp [kc];rw [h9,g3];linarith
 have q:(qc9:G)/((D2:G)*SC)<=o (push (fun z=>z.2.1) j2):=by
  rw [show j2=fun z=>za z.1*qm kg z.1.2.2.2 z.2 from rfl,qdt]
  have h:=km (fun y:O×O=>qd1 y.1.1 y.2.1) D2 (by dsimp [D2];omega) (fun ⟨y1,y2⟩=> by fin_cases y1 <;> fin_cases y2 <;> decide)
  have a:(∑ y:O×O,z6 (qd1 y.1.1 y.2.1) D2)=qc9:=by
   simp only [_sp,_f3];rfl
  dsimp only [z6] at a;rw [a] at h;exact h
 have r:(qda:G)/((D2:G)*SC)<=o (push (fun z=>z.2.2) j2):=by
  rw [show j2=fun z=>za z.1*qm kg z.1.2.2.2 z.2 from rfl,qdu]
  have h:=km (fun z:O×O=>qd2 z.1.1 z.2.1) D2 (by dsimp [D2];omega) (fun ⟨z1,z2⟩=> by fin_cases z1 <;> fin_cases z2 <;> decide)
  have a:(∑ z:O×O,z6 (qd2 z.1.1 z.2.1) D2)=qda:=by
   simp only [_sp,_f3];rfl
  dsimp only [z6] at a;rw [a] at h;exact h
 have i:(qck:G)/((D2:G)*SC)<=o (push (fun z=>(z.2.1,z.1.1)) j2):=by
  rw [show j2=fun z=>za z.1*qm kg z.1.2.2.2 z.2 from rfl,qdn]
  have h:=km (fun yw:(O×O)×I=>qcu yw.2.1 yw.1.1.1 yw.1.2.1) D2 (by dsimp [D2];omega) (fun ⟨⟨y1,y2⟩,w⟩=> by fin_cases y1 <;> fin_cases y2 <;> fin_cases w <;> decide)
  have a:(∑ yw:(O×O)×I,z6 (qcu yw.2.1 yw.1.1.1 yw.1.2.1) D2)=qck:=by
   simp only [_sp,_f3,_f2];rfl
  dsimp only [z6] at a;rw [a] at h;exact h
 have j:(qcl:G)/((D2:G)*SC)<=o (push (fun z=>(z.2.2,z.1.1)) j2):=by
  rw [show j2=fun z=>za z.1*qm kg z.1.2.2.2 z.2 from rfl,qdo]
  have h:=km (fun zw:(O×O)×I=>qcv zw.2.1 zw.1.1.1 zw.1.2.1) D2 (by dsimp [D2];omega) (fun ⟨⟨z1,z2⟩,w⟩=> by fin_cases z1 <;> fin_cases z2 <;> fin_cases w <;> decide)
  have a:(∑ zw:(O×O)×I,z6 (qcv zw.2.1 zw.1.1.1 zw.1.2.1) D2)=qcl:=by
   simp only [_sp,_f3,_f2];rfl
  dsimp only [z6] at a;rw [a] at h;exact h
 have k:(qcm:G)/((1000000:G)*SC)<=o (push (fun t=>(t.2.1,t.2.2.1,t.1)) za):=by
  rw [qdp]
  have h:=km (fun uvw:E×E×I=>zk uvw.2.2.1 uvw.1.1 uvw.2.1.1) 1000000 (by omega) (fun ⟨u,v,w⟩=> by fin_cases u <;> fin_cases v <;> fin_cases w <;> decide)
  have a:(∑ uvw:E×E×I,z6 (zk uvw.2.2.1 uvw.1.1 uvw.2.1.1) 1000000)=qcm:=by
   simp only [_sp,_f4,_f2];rfl
  dsimp only [z6] at a;rw [a] at h;exact_mod_cast h
 have b:o (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) j2)<=(qbt:G)/((D2:G)*SC):=by
  rw [show j2=fun z=>za z.1*qm kg z.1.2.2.2 z.2 from rfl,qc7]
  have h:=xz (fun wuy:(I×E)×(O×O)=>qbr wuy.1.1.1 wuy.1.2.1 wuy.2.1.1 wuy.2.2.1) D2 (by dsimp [D2];omega) (fun ⟨⟨w,u⟩,⟨y1,y2⟩⟩=> by fin_cases w <;> fin_cases u <;> fin_cases y1 <;> fin_cases y2 <;> decide) (fun ⟨⟨w,u⟩,⟨y1,y2⟩⟩=> by fin_cases w <;> fin_cases u <;> fin_cases y1 <;> fin_cases y2 <;> decide)
  have a:(∑ wuy:(I×E)×(O×O),j3 (qbr wuy.1.1.1 wuy.1.2.1 wuy.2.1.1 wuy.2.2.1) D2)=qbt:=by
   simp only [_sp,_f2,_f4,_f3];rfl
  dsimp only [j3] at a;rw [a] at h;exact h
 have e:o (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) j2)<=(qbu:G)/((D2:G)*SC):=by
  rw [show j2=fun z=>za z.1*qm kg z.1.2.2.2 z.2 from rfl,qc8]
  have h:=xz (fun vzw:E×(O×O)×I=>qbs vzw.2.2.1 vzw.1.1 vzw.2.1.1.1 vzw.2.1.2.1) D2 (by dsimp [D2];omega) (fun ⟨v,⟨z1,z2⟩,w⟩=> by fin_cases v <;> fin_cases z1 <;> fin_cases z2 <;> fin_cases w <;> decide) (fun ⟨v,⟨z1,z2⟩,w⟩=> by fin_cases v <;> fin_cases z1 <;> fin_cases z2 <;> fin_cases w <;> decide)
  have a:(∑ vzw:E×(O×O)×I,j3 (qbs vzw.2.2.1 vzw.1.1 vzw.2.1.1.1 vzw.2.1.2.1) D2)=qbu:=by
   simp only [_sp,_f4,_f3,_f2];rfl
  dsimp only [j3] at a;rw [a] at h;exact h
 have h6:qb9=1414504308908429924:=rfl
 have h7:qc9=848702411234957502914:=rfl
 have h8:qda=848702411234957502914:=rfl
 have h2:qck=1014302771940206549774:=rfl
 have h3:qcl=1014302771940206549774:=rfl
 have h4:qcm=8302402526880370:=rfl
 have h0:qbt=1261413525981741715199:=rfl
 have h1:qbu=1261413525981741715199:=rfl
 rw [h6] at h5
 rw [h7] at q;rw [h8] at r;rw [h2] at i;rw [h3] at j
 rw [h4] at k;rw [h0] at b;rw [h1] at e
 dsimp only [x8,D2,SC] at h5 q r i j k b e ⊢
 norm_num at h5 q r i j k b e
 rw [g0,g1,lt_min_iff]
 constructor <;> linarith
end
end M
theorem OMA.disproof : ¬ (type_of% @OMA.S_itp_broadcast_channel.main) :=
  M.qb5
    M.qeq M.qd3 M.qd4
    M.qen M.qd6 M.qd7
    M.qep M.qeo
    M.qek M.qel M.qer
    M.qew M.qet M.qeu M.qev
    M.qes
