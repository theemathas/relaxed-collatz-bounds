import Bounds.HorizonLoop

namespace Bounds.Horizon
open RelaxedCollatz Density

variable {x a b H y : ℕ} {ρ d : ℚ}

def Retry (x H : ℕ) (d : ℚ) : Prop :=
  ∃ a b y, Runs x a b y ∧ 12 ≤ a ∧ 151/1000 ≤ ratio a b ∧
    (x:ℚ)+d = ratio a b * (y+1) ∧ b ≤ H

theorem pass (h : Enough ρ) (hx : 50000 ≤ x) (hx4 : x%4 = 3)
    (hd : 1 ≤ d) (hd' : d ≤ 5/2) (ready : Retry x H d) :
    Done x H ρ ∨ ∃ d' : ℚ, d+1/256 ≤ d' ∧ d' ≤ 5/2 ∧ Retry x H d' := by
  obtain ⟨a,b,y,p,ha,hr,he,hb⟩ := ready
  have hy := Within.pos (n:=a+b) (x:=x) (y:=y) ⟨a,b,p,le_rfl⟩ (by omega)
  rcases land p hy hb h hr with win|⟨i,j,z,q,hs,hs',hw⟩
  · exact .inl win
  have low : 1/128 ≤ ratio (a+i) (b+j) := by
    rw [ratio_append]
    linarith [mul_le_mul_of_nonneg_left hs (ratio_pos a b).le]
  have eq : (x:ℚ)+d = ratio (a+i) (b+j) * (z+1/2) := by
    rw [he,hs',ratio_append,mul_assoc]
  obtain ⟨u,v,_,hv,result⟩ := stage localRule hd' 130000 (p.append q) (by omega) low
    (by norm_num;linarith) (by linarith) (by linarith)
  by_cases hg : H ≤ b+j+26001000
  · exact .inl (finish h (p.append q) (by linarith) hw hg)
  have hcost : ∀ g, g ≤ v+19 → g ≤ H := by intro g hg;omega
  rcases result with ⟨g,r,hgain,hoff⟩ | ⟨D,t,hD,hD',hu,ht,ht',heq⟩
  · exact .inl (.inr ⟨_,_,_,r,hcost _ (by omega),by linarith⟩)
  · obtain ⟨_,ch⟩ := choiceRule x hx4 _ D ht ht' (by linarith) hD'
    obtain ⟨a',b',y',r,_,hb',hh⟩ := ch.lift hx hu ht hD' heq
    rcases hh with ⟨hr',hoff⟩|⟨hcap,ha',hr',he'⟩
    · exact .inl (.inr ⟨_,_,_,r,hcost _ hb',by linarith⟩)
    · exact .inr ⟨D,hD,hcap,a',b',y',r,ha',hr',he',hcost _ hb'⟩

theorem iterate (h : Enough ρ) (hx : 50000 ≤ x) (hx4 : x%4 = 3)
    (fuel : ℕ) (hd : 1 ≤ d) (hd' : d ≤ 5/2)
    (hf : 5/2 < d + fuel/256) (ready : Retry x H d) : Done x H ρ := by
  induction fuel generalizing d with
  | zero => norm_num at hf; linarith
  | succ fuel ih =>
    push_cast at hf
    rcases pass h hx hx4 hd hd' ready with win | ⟨d',hi,hcap,ready'⟩
    · exact win
    exact ih (by linarith : 1 ≤ d') hcap (by linarith) ready'

theorem stop (h : Enough ρ) (hx : 50000 ≤ x) (H : ℕ) : Done x H ρ := by
  by_cases ht : H ≤ 26001000
  · exact quick h x ht
  by_cases hx4 : x%4 = 3
  · rcases localRule x with ⟨a,b,y,p,hb,hr,_,he⟩ | ⟨j,k,d,⟨_,hd,hd',_⟩,ready⟩
    · exact .inr ⟨a,b,y,p,by omega,by linarith⟩
    · obtain ⟨a,b,y,p,hb,ha,hr,he⟩ := ready hx
      exact iterate h hx hx4 385 hd hd' (by norm_num;linarith) ⟨a,b,y,p,ha,hr,he,by omega⟩
  by_cases he : x%2 = 0
  · have p := Runs.down (Runs.nil (x/2))
    rw [show 2*(x/2) = x by omega] at p
    exact .inr ⟨_,_,_,p,by omega,by norm_num [ratio]⟩
  have p := Runs.down (Runs.down (Runs.nil ((3*x+1)/4)))
  rw [show 2*(2*((3*x+1)/4)) = 3*x+1 by omega] at p
  exact .inr ⟨_,_,_,Runs.up p,by omega,by norm_num [ratio]⟩

end Bounds.Horizon
