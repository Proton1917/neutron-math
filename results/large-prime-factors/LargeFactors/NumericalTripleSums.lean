module

public import LargeFactors.FiniteIntegralTriples

/-! 三标记积分的分组下界。每段整数和由内核直接求值。
求和范围与常数由 checks/triple_table.py 生成。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical.TripleGrid

set_option maxHeartbeats 100000000

def PartialSum (a n v : ℕ) := (∑ i ∈ Finset.range n, value (a+i)) = v

theorem merge {a n m x y : ℕ} (h : PartialSum a n x) (g : PartialSum (a+n) m y) :
    PartialSum a (n+m) (x+y) := by
  unfold PartialSum at *
  rw [Finset.sum_range_add, h]
  simp only [add_assoc] at g
  rw [g]

theorem partialSum {a d x : ℕ} (h : block value d a = x) : PartialSum a (2^d) x := by
  rw [block_eq] at h
  exact h

private theorem sum780_64 : PartialSum 780 64 2467399066272428 :=
  partialSum (d := 6) (by decide +kernel)

private theorem sum844_16 : PartialSum 844 16 4082233715320095 :=
  partialSum (d := 4) (by decide +kernel)

private theorem sum860_8 : PartialSum 860 8 3083990846053696 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum868_8 : PartialSum 868 8 3888963027588204 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum860_16 : PartialSum 860 16 6972953873641900 :=
  merge (a := 860) (n := 8) (m := 8) (x := 3083990846053696) (y := 3888963027588204)
    sum860_8 sum868_8

private theorem sum844_32 : PartialSum 844 32 11055187588961995 :=
  merge (a := 844) (n := 16) (m := 16) (x := 4082233715320095) (y := 6972953873641900)
    sum844_16 sum860_16

private theorem sum876_4 : PartialSum 876 4 2269917817228838 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum880_4 : PartialSum 880 4 2498653982861559 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum876_8 : PartialSum 876 8 4768571800090397 :=
  merge (a := 876) (n := 4) (m := 4) (x := 2269917817228838) (y := 2498653982861559)
    sum876_4 sum880_4

private theorem sum884_4 : PartialSum 884 4 2735682655151476 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum888_4 : PartialSum 888 4 2939654881020709 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum884_8 : PartialSum 884 8 5675337536172185 :=
  merge (a := 884) (n := 4) (m := 4) (x := 2735682655151476) (y := 2939654881020709)
    sum884_4 sum888_4

private theorem sum876_16 : PartialSum 876 16 10443909336262582 :=
  merge (a := 876) (n := 8) (m := 8) (x := 4768571800090397) (y := 5675337536172185)
    sum876_8 sum884_8

private theorem sum892_4 : PartialSum 892 4 3117347975918617 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum896_4 : PartialSum 896 4 3296215333344060 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum892_8 : PartialSum 892 8 6413563309262677 :=
  merge (a := 892) (n := 4) (m := 4) (x := 3117347975918617) (y := 3296215333344060)
    sum892_4 sum896_4

private theorem sum900_4 : PartialSum 900 4 3475821184139198 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum904_4 : PartialSum 904 4 3655680203340829 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum900_8 : PartialSum 900 8 7131501387480027 :=
  merge (a := 900) (n := 4) (m := 4) (x := 3475821184139198) (y := 3655680203340829)
    sum900_4 sum904_4

private theorem sum892_16 : PartialSum 892 16 13545064696742704 :=
  merge (a := 892) (n := 8) (m := 8) (x := 6413563309262677) (y := 7131501387480027)
    sum892_8 sum900_8

private theorem sum876_32 : PartialSum 876 32 23988974033005286 :=
  merge (a := 876) (n := 16) (m := 16) (x := 10443909336262582) (y := 13545064696742704)
    sum876_16 sum892_16

private theorem sum844_64 : PartialSum 844 64 35044161621967281 :=
  merge (a := 844) (n := 32) (m := 32) (x := 11055187588961995) (y := 23988974033005286)
    sum844_32 sum876_32

private theorem sum780_128 : PartialSum 780 128 37511560688239709 :=
  merge (a := 780) (n := 64) (m := 64) (x := 2467399066272428) (y := 35044161621967281)
    sum780_64 sum844_64

private theorem sum908_4 : PartialSum 908 4 3835308777852207 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum912_4 : PartialSum 912 4 4014258636477453 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum908_8 : PartialSum 908 8 7849567414329660 :=
  merge (a := 908) (n := 4) (m := 4) (x := 3835308777852207) (y := 4014258636477453)
    sum908_4 sum912_4

private theorem sum916_4 : PartialSum 916 4 4192035027464090 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum920_2 : PartialSum 920 2 2162186055240301 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum922_2 : PartialSum 922 2 2205976439608849 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum920_4 : PartialSum 920 4 4368162494849150 :=
  merge (a := 920) (n := 2) (m := 2) (x := 2162186055240301) (y := 2205976439608849)
    sum920_2 sum922_2

private theorem sum916_8 : PartialSum 916 8 8560197522313240 :=
  merge (a := 916) (n := 4) (m := 4) (x := 4192035027464090) (y := 4368162494849150)
    sum916_4 sum920_4

private theorem sum908_16 : PartialSum 908 16 16409764936642900 :=
  merge (a := 908) (n := 8) (m := 8) (x := 7849567414329660) (y := 8560197522313240)
    sum908_8 sum916_8

private theorem sum924_2 : PartialSum 924 2 2249495077110309 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum926_2 : PartialSum 926 2 2292702414968129 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum924_4 : PartialSum 924 4 4542197492078438 :=
  merge (a := 924) (n := 2) (m := 2) (x := 2249495077110309) (y := 2292702414968129)
    sum924_2 sum926_2

private theorem sum928_2 : PartialSum 928 2 2335574635833484 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum930_2 : PartialSum 930 2 2378094035111345 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum928_4 : PartialSum 928 4 4713668670944829 :=
  merge (a := 928) (n := 2) (m := 2) (x := 2335574635833484) (y := 2378094035111345)
    sum928_2 sum930_2

private theorem sum924_8 : PartialSum 924 8 9255866163023267 :=
  merge (a := 924) (n := 4) (m := 4) (x := 4542197492078438) (y := 4713668670944829)
    sum924_4 sum928_4

private theorem sum932_2 : PartialSum 932 2 2420216531785978 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum934_2 : PartialSum 934 2 2461923295018319 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum932_4 : PartialSum 932 4 4882139826804297 :=
  merge (a := 932) (n := 2) (m := 2) (x := 2420216531785978) (y := 2461923295018319)
    sum932_2 sum934_2

private theorem sum936_2 : PartialSum 936 2 2503188149299634 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum938_2 : PartialSum 938 2 2543977893101616 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum936_4 : PartialSum 936 4 5047166042401250 :=
  merge (a := 936) (n := 2) (m := 2) (x := 2503188149299634) (y := 2543977893101616)
    sum936_2 sum938_2

private theorem sum932_8 : PartialSum 932 8 9929305869205547 :=
  merge (a := 932) (n := 4) (m := 4) (x := 4882139826804297) (y := 5047166042401250)
    sum932_4 sum936_4

private theorem sum924_16 : PartialSum 924 16 19185172032228814 :=
  merge (a := 924) (n := 8) (m := 8) (x := 9255866163023267) (y := 9929305869205547)
    sum924_8 sum932_8

private theorem sum908_32 : PartialSum 908 32 35594936968871714 :=
  merge (a := 908) (n := 16) (m := 16) (x := 16409764936642900) (y := 19185172032228814)
    sum908_16 sum924_16

private theorem sum940_2 : PartialSum 940 2 2584272137627999 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum942_2 : PartialSum 942 2 2624044421634585 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum940_4 : PartialSum 940 4 5208316559262584 :=
  merge (a := 940) (n := 2) (m := 2) (x := 2584272137627999) (y := 2624044421634585)
    sum940_2 sum942_2

private theorem sum944_2 : PartialSum 944 2 2663262109674945 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum946_2 : PartialSum 946 2 2701908958576304 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum944_4 : PartialSum 944 4 5365171068251249 :=
  merge (a := 944) (n := 2) (m := 2) (x := 2663262109674945) (y := 2701908958576304)
    sum944_2 sum946_2

private theorem sum940_8 : PartialSum 940 8 10573487627513833 :=
  merge (a := 940) (n := 4) (m := 4) (x := 5208316559262584) (y := 5365171068251249)
    sum940_4 sum944_4

private theorem sum948_2 : PartialSum 948 2 2739964024476758 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum950_2 : PartialSum 950 2 2777422532114139 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum948_4 : PartialSum 948 4 5517386556590897 :=
  merge (a := 948) (n := 2) (m := 2) (x := 2739964024476758) (y := 2777422532114139)
    sum948_2 sum950_2

private theorem sum952_2 : PartialSum 952 2 2814265154919566 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum954_2 : PartialSum 954 2 2850477977506410 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum952_4 : PartialSum 952 4 5664743132425976 :=
  merge (a := 952) (n := 2) (m := 2) (x := 2814265154919566) (y := 2850477977506410)
    sum952_2 sum954_2

private theorem sum948_8 : PartialSum 948 8 11182129689016873 :=
  merge (a := 948) (n := 4) (m := 4) (x := 5517386556590897) (y := 5664743132425976)
    sum948_4 sum952_4

private theorem sum940_16 : PartialSum 940 16 21755617316530706 :=
  merge (a := 940) (n := 8) (m := 8) (x := 10573487627513833) (y := 11182129689016873)
    sum940_8 sum948_8

private theorem sum956_2 : PartialSum 956 2 2886047425028037 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum958_2 : PartialSum 958 2 2920960185243230 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum956_4 : PartialSum 956 4 5807007610271267 :=
  merge (a := 956) (n := 2) (m := 2) (x := 2886047425028037) (y := 2920960185243230)
    sum956_2 sum958_2

private theorem sum960_2 : PartialSum 960 2 2955209768652856 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum962_2 : PartialSum 962 2 2988763973819715 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum960_4 : PartialSum 960 4 5943973742472571 :=
  merge (a := 960) (n := 2) (m := 2) (x := 2955209768652856) (y := 2988763973819715)
    sum960_2 sum962_2

private theorem sum956_8 : PartialSum 956 8 11750981352743838 :=
  merge (a := 956) (n := 4) (m := 4) (x := 5807007610271267) (y := 5943973742472571)
    sum956_4 sum960_4

private theorem sum964_2 : PartialSum 964 2 3021613342592965 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum966_2 : PartialSum 966 2 3053749388811161 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum964_4 : PartialSum 964 4 6075362731404126 :=
  merge (a := 964) (n := 2) (m := 2) (x := 3021613342592965) (y := 3053749388811161)
    sum964_2 sum966_2

private theorem sum968_2 : PartialSum 968 2 3085121524184930 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum970_2 : PartialSum 970 2 3115753684082306 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum968_4 : PartialSum 968 4 6200875208267236 :=
  merge (a := 968) (n := 2) (m := 2) (x := 3085121524184930) (y := 3115753684082306)
    sum968_2 sum970_2

private theorem sum964_8 : PartialSum 964 8 12276237939671362 :=
  merge (a := 964) (n := 4) (m := 4) (x := 6075362731404126) (y := 6200875208267236)
    sum964_4 sum968_4

private theorem sum956_16 : PartialSum 956 16 24027219292415200 :=
  merge (a := 956) (n := 8) (m := 8) (x := 11750981352743838) (y := 12276237939671362)
    sum956_8 sum964_8

private theorem sum940_32 : PartialSum 940 32 45782836608945906 :=
  merge (a := 940) (n := 16) (m := 16) (x := 21755617316530706) (y := 24027219292415200)
    sum940_16 sum956_16

private theorem sum908_64 : PartialSum 908 64 81377773577817620 :=
  merge (a := 908) (n := 32) (m := 32) (x := 35594936968871714) (y := 45782836608945906)
    sum908_32 sum940_32

private theorem sum972_2 : PartialSum 972 2 3145592841920826 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum974_2 : PartialSum 974 2 3174637546757248 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum972_4 : PartialSum 972 4 6320230388678074 :=
  merge (a := 972) (n := 2) (m := 2) (x := 3145592841920826) (y := 3174637546757248)
    sum972_2 sum974_2

private theorem sum976_2 : PartialSum 976 2 3202860668245045 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum978_1 : PartialSum 978 1 1610243809220010 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum979_1 : PartialSum 979 1 1620009310456333 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum978_2 : PartialSum 978 2 3230253119676343 :=
  merge (a := 978) (n := 1) (m := 1) (x := 1610243809220010) (y := 1620009310456333)
    sum978_1 sum979_1

private theorem sum976_4 : PartialSum 976 4 6433113787921388 :=
  merge (a := 976) (n := 2) (m := 2) (x := 3202860668245045) (y := 3230253119676343)
    sum976_2 sum978_2

private theorem sum972_8 : PartialSum 972 8 12753344176599462 :=
  merge (a := 972) (n := 4) (m := 4) (x := 6320230388678074) (y := 6433113787921388)
    sum972_4 sum976_4

private theorem sum980_1 : PartialSum 980 1 1623634123654599 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum981_1 : PartialSum 981 1 1633142585689931 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum980_2 : PartialSum 980 2 3256776709344530 :=
  merge (a := 980) (n := 1) (m := 1) (x := 1623634123654599) (y := 1633142585689931)
    sum980_1 sum981_1

private theorem sum982_1 : PartialSum 982 1 1636592927486626 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum983_1 : PartialSum 983 1 1645848430163605 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum982_2 : PartialSum 982 2 3282441357650231 :=
  merge (a := 982) (n := 1) (m := 1) (x := 1636592927486626) (y := 1645848430163605)
    sum982_1 sum983_1

private theorem sum980_4 : PartialSum 980 4 6539218066994761 :=
  merge (a := 980) (n := 2) (m := 2) (x := 3256776709344530) (y := 3282441357650231)
    sum980_2 sum982_2

private theorem sum984_1 : PartialSum 984 1 1649102517844179 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum985_1 : PartialSum 985 1 1658090774858466 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum984_2 : PartialSum 984 2 3307193292702645 :=
  merge (a := 984) (n := 1) (m := 1) (x := 1649102517844179) (y := 1658090774858466)
    sum984_1 sum985_1

private theorem sum986_1 : PartialSum 986 1 1661155647787365 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum987_1 : PartialSum 987 1 1669881857407417 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum986_2 : PartialSum 986 2 3331037505194782 :=
  merge (a := 986) (n := 1) (m := 1) (x := 1661155647787365) (y := 1669881857407417)
    sum986_1 sum987_1

private theorem sum984_4 : PartialSum 984 4 6638230797897427 :=
  merge (a := 984) (n := 2) (m := 2) (x := 3307193292702645) (y := 3331037505194782)
    sum984_2 sum986_2

private theorem sum980_8 : PartialSum 980 8 13177448864892188 :=
  merge (a := 980) (n := 4) (m := 4) (x := 6539218066994761) (y := 6638230797897427)
    sum980_4 sum984_4

private theorem sum972_16 : PartialSum 972 16 25930793041491650 :=
  merge (a := 972) (n := 8) (m := 8) (x := 12753344176599462) (y := 13177448864892188)
    sum972_8 sum980_8

private theorem sum988_1 : PartialSum 988 1 1672754969985367 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum989_1 : PartialSum 989 1 1681214763241120 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum988_2 : PartialSum 988 2 3353969733226487 :=
  merge (a := 988) (n := 1) (m := 1) (x := 1672754969985367) (y := 1681214763241120)
    sum988_1 sum989_1

private theorem sum990_1 : PartialSum 990 1 1683883507156739 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum991_1 : PartialSum 991 1 1692072534709667 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum990_2 : PartialSum 990 2 3375956041866406 :=
  merge (a := 990) (n := 1) (m := 1) (x := 1683883507156739) (y := 1692072534709667)
    sum990_1 sum991_1

private theorem sum988_4 : PartialSum 988 4 6729925775092893 :=
  merge (a := 988) (n := 2) (m := 2) (x := 3353969733226487) (y := 3375956041866406)
    sum988_2 sum990_2

private theorem sum992_1 : PartialSum 992 1 1694534156037160 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum993_1 : PartialSum 993 1 1702448195924197 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum992_2 : PartialSum 992 2 3396982351961357 :=
  merge (a := 992) (n := 1) (m := 1) (x := 1694534156037160) (y := 1702448195924197)
    sum992_1 sum993_1

private theorem sum994_1 : PartialSum 994 1 1704710714234167 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum995_1 : PartialSum 995 1 1712334939586022 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum994_2 : PartialSum 994 2 3417045653820189 :=
  merge (a := 994) (n := 1) (m := 1) (x := 1704710714234167) (y := 1712334939586022)
    sum994_1 sum995_1

private theorem sum992_4 : PartialSum 992 4 6814028005781546 :=
  merge (a := 992) (n := 2) (m := 2) (x := 3396982351961357) (y := 3417045653820189)
    sum992_2 sum994_2

private theorem sum988_8 : PartialSum 988 8 13543953780874439 :=
  merge (a := 988) (n := 4) (m := 4) (x := 6729925775092893) (y := 6814028005781546)
    sum988_4 sum992_4

private theorem sum996_1 : PartialSum 996 1 1714396031609737 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum997_1 : PartialSum 997 1 1721736939822734 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum996_2 : PartialSum 996 2 3436132971432471 :=
  merge (a := 996) (n := 1) (m := 1) (x := 1714396031609737) (y := 1721736939822734)
    sum996_1 sum997_1

private theorem sum998_1 : PartialSum 998 1 1723583546175297 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum999_1 : PartialSum 999 1 1730626128425479 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum998_2 : PartialSum 998 2 3454209674600776 :=
  merge (a := 998) (n := 1) (m := 1) (x := 1723583546175297) (y := 1730626128425479)
    sum998_1 sum999_1

private theorem sum996_4 : PartialSum 996 4 6890342646033247 :=
  merge (a := 996) (n := 2) (m := 2) (x := 3436132971432471) (y := 3454209674600776)
    sum996_2 sum998_2

private theorem sum1000_1 : PartialSum 1000 1 1730576682200210 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1001_1 : PartialSum 1001 1 1737189159876953 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1000_2 : PartialSum 1000 2 3467765842077163 :=
  merge (a := 1000) (n := 1) (m := 1) (x := 1730576682200210) (y := 1737189159876953)
    sum1000_1 sum1001_1

private theorem sum1002_1 : PartialSum 1002 1 1738613131022829 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1003_1 : PartialSum 1003 1 1745041729041314 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1002_2 : PartialSum 1002 2 3483654860064143 :=
  merge (a := 1002) (n := 1) (m := 1) (x := 1738613131022829) (y := 1745041729041314)
    sum1002_1 sum1003_1

private theorem sum1000_4 : PartialSum 1000 4 6951420702141306 :=
  merge (a := 1000) (n := 2) (m := 2) (x := 3467765842077163) (y := 3483654860064143)
    sum1000_2 sum1002_2

private theorem sum996_8 : PartialSum 996 8 13841763348174553 :=
  merge (a := 996) (n := 4) (m := 4) (x := 6890342646033247) (y := 6951420702141306)
    sum996_4 sum1000_4

private theorem sum988_16 : PartialSum 988 16 27385717129048992 :=
  merge (a := 988) (n := 8) (m := 8) (x := 13543953780874439) (y := 13841763348174553)
    sum988_8 sum996_8

private theorem sum972_32 : PartialSum 972 32 53316510170540642 :=
  merge (a := 972) (n := 16) (m := 16) (x := 25930793041491650) (y := 27385717129048992)
    sum972_16 sum988_16

private theorem sum1004_1 : PartialSum 1004 1 1746243328908489 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1005_1 : PartialSum 1005 1 1752359663149420 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1004_2 : PartialSum 1004 2 3498602992057909 :=
  merge (a := 1004) (n := 1) (m := 1) (x := 1746243328908489) (y := 1752359663149420)
    sum1004_1 sum1005_1

private theorem sum1006_1 : PartialSum 1006 1 1753335395099744 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1007_1 : PartialSum 1007 1 1759116618954450 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1006_2 : PartialSum 1006 2 3512452014054194 :=
  merge (a := 1006) (n := 1) (m := 1) (x := 1753335395099744) (y := 1759116618954450)
    sum1006_1 sum1007_1

private theorem sum1004_4 : PartialSum 1004 4 7011055006112103 :=
  merge (a := 1004) (n := 2) (m := 2) (x := 3498602992057909) (y := 3512452014054194)
    sum1004_2 sum1006_2

private theorem sum1008_1 : PartialSum 1008 1 1759856073901158 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1009_1 : PartialSum 1009 1 1765315183677573 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1008_2 : PartialSum 1008 2 3525171257578731 :=
  merge (a := 1008) (n := 1) (m := 1) (x := 1759856073901158) (y := 1765315183677573)
    sum1008_1 sum1009_1

private theorem sum1010_1 : PartialSum 1010 1 1765819531136453 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1011_1 : PartialSum 1011 1 1770946254726664 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1010_2 : PartialSum 1010 2 3536765785863117 :=
  merge (a := 1010) (n := 1) (m := 1) (x := 1765819531136453) (y := 1770946254726664)
    sum1010_1 sum1011_1

private theorem sum1008_4 : PartialSum 1008 4 7061937043441848 :=
  merge (a := 1008) (n := 2) (m := 2) (x := 3525171257578731) (y := 3536765785863117)
    sum1008_2 sum1010_2

private theorem sum1004_8 : PartialSum 1004 8 14072992049553951 :=
  merge (a := 1004) (n := 4) (m := 4) (x := 7011055006112103) (y := 7061937043441848)
    sum1004_4 sum1008_4

private theorem sum1012_1 : PartialSum 1012 1 1771228598989464 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1013_1 : PartialSum 1013 1 1776036307228871 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1012_2 : PartialSum 1012 2 3547264906218335 :=
  merge (a := 1012) (n := 1) (m := 1) (x := 1771228598989464) (y := 1776036307228871)
    sum1012_1 sum1013_1

private theorem sum1014_1 : PartialSum 1014 1 1776085980853592 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1015_1 : PartialSum 1015 1 1780564192250523 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1014_2 : PartialSum 1014 2 3556650173104115 :=
  merge (a := 1014) (n := 1) (m := 1) (x := 1776085980853592) (y := 1780564192250523)
    sum1014_1 sum1015_1

private theorem sum1012_4 : PartialSum 1012 4 7103915079322450 :=
  merge (a := 1012) (n := 2) (m := 2) (x := 3547264906218335) (y := 3556650173104115)
    sum1012_2 sum1014_2

private theorem sum1016_1 : PartialSum 1016 1 1780382454732990 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1017_1 : PartialSum 1017 1 1785198467124987 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1016_2 : PartialSum 1016 2 3565580921857977 :=
  merge (a := 1016) (n := 1) (m := 1) (x := 1780382454732990) (y := 1785198467124987)
    sum1016_1 sum1017_1

private theorem sum1018_1 : PartialSum 1018 1 1786879742812370 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1019_1 : PartialSum 1019 1 1780615692869190 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1018_2 : PartialSum 1018 2 3567495435681560 :=
  merge (a := 1018) (n := 1) (m := 1) (x := 1786879742812370) (y := 1780615692869190)
    sum1018_1 sum1019_1

private theorem sum1016_4 : PartialSum 1016 4 7133076357539537 :=
  merge (a := 1016) (n := 2) (m := 2) (x := 3565580921857977) (y := 3567495435681560)
    sum1016_2 sum1018_2

private theorem sum1012_8 : PartialSum 1012 8 14236991436861987 :=
  merge (a := 1012) (n := 4) (m := 4) (x := 7103915079322450) (y := 7133076357539537)
    sum1012_4 sum1016_4

private theorem sum1004_16 : PartialSum 1004 16 28309983486415938 :=
  merge (a := 1004) (n := 8) (m := 8) (x := 14072992049553951) (y := 14236991436861987)
    sum1004_8 sum1012_8

private theorem sum1020_1 : PartialSum 1020 1 1774279287924789 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1021_1 : PartialSum 1021 1 1767884900589515 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1020_2 : PartialSum 1020 2 3542164188514304 :=
  merge (a := 1020) (n := 1) (m := 1) (x := 1774279287924789) (y := 1767884900589515)
    sum1020_1 sum1021_1

private theorem sum1022_1 : PartialSum 1022 1 1761433860697591 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1023_1 : PartialSum 1023 1 1754913386078905 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1022_2 : PartialSum 1022 2 3516347246776496 :=
  merge (a := 1022) (n := 1) (m := 1) (x := 1761433860697591) (y := 1754913386078905)
    sum1022_1 sum1023_1

private theorem sum1020_4 : PartialSum 1020 4 7058511435290800 :=
  merge (a := 1020) (n := 2) (m := 2) (x := 3542164188514304) (y := 3516347246776496)
    sum1020_2 sum1022_2

private theorem sum1024_1 : PartialSum 1024 1 1748337140757213 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1025_1 : PartialSum 1025 1 1741704344388478 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1024_2 : PartialSum 1024 2 3490041485145691 :=
  merge (a := 1024) (n := 1) (m := 1) (x := 1748337140757213) (y := 1741704344388478)
    sum1024_1 sum1025_1

private theorem sum1026_1 : PartialSum 1026 1 1735016589886303 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1027_1 : PartialSum 1027 1 1728261139212886 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1026_2 : PartialSum 1026 2 3463277729099189 :=
  merge (a := 1026) (n := 1) (m := 1) (x := 1735016589886303) (y := 1728261139212886)
    sum1026_1 sum1027_1

private theorem sum1024_4 : PartialSum 1024 4 6953319214244880 :=
  merge (a := 1024) (n := 2) (m := 2) (x := 3490041485145691) (y := 3463277729099189)
    sum1024_2 sum1026_2

private theorem sum1020_8 : PartialSum 1020 8 14011830649535680 :=
  merge (a := 1020) (n := 4) (m := 4) (x := 7058511435290800) (y := 6953319214244880)
    sum1020_4 sum1024_4

private theorem sum1028_1 : PartialSum 1028 1 1721451657154056 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1029_1 : PartialSum 1029 1 1714587140316900 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1028_2 : PartialSum 1028 2 3436038797470956 :=
  merge (a := 1028) (n := 1) (m := 1) (x := 1721451657154056) (y := 1714587140316900)
    sum1028_1 sum1029_1

private theorem sum1030_1 : PartialSum 1030 1 1707669454176731 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1031_1 : PartialSum 1031 1 1700685907680862 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1030_2 : PartialSum 1030 2 3408355361857593 :=
  merge (a := 1030) (n := 1) (m := 1) (x := 1707669454176731) (y := 1700685907680862)
    sum1030_1 sum1031_1

private theorem sum1028_4 : PartialSum 1028 4 6844394159328549 :=
  merge (a := 1028) (n := 2) (m := 2) (x := 3436038797470956) (y := 3408355361857593)
    sum1028_2 sum1030_2

private theorem sum1032_1 : PartialSum 1032 1 1693650174360552 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1033_1 : PartialSum 1033 1 1686561023460609 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1032_2 : PartialSum 1032 2 3380211197821161 :=
  merge (a := 1032) (n := 1) (m := 1) (x := 1693650174360552) (y := 1686561023460609)
    sum1032_1 sum1033_1

private theorem sum1034_1 : PartialSum 1034 1 1679420600965213 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1035_1 : PartialSum 1035 1 1672216259416552 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1034_2 : PartialSum 1034 2 3351636860381765 :=
  merge (a := 1034) (n := 1) (m := 1) (x := 1679420600965213) (y := 1672216259416552)
    sum1034_1 sum1035_1

private theorem sum1032_4 : PartialSum 1032 4 6731848058202926 :=
  merge (a := 1032) (n := 2) (m := 2) (x := 3380211197821161) (y := 3351636860381765)
    sum1032_2 sum1034_2

private theorem sum1028_8 : PartialSum 1028 8 13576242217531475 :=
  merge (a := 1028) (n := 4) (m := 4) (x := 6844394159328549) (y := 6731848058202926)
    sum1028_4 sum1032_4

private theorem sum1020_16 : PartialSum 1020 16 27588072867067155 :=
  merge (a := 1020) (n := 8) (m := 8) (x := 14011830649535680) (y := 13576242217531475)
    sum1020_8 sum1028_8

private theorem sum1004_32 : PartialSum 1004 32 55898056353483093 :=
  merge (a := 1004) (n := 16) (m := 16) (x := 28309983486415938) (y := 27588072867067155)
    sum1004_16 sum1020_16

private theorem sum972_64 : PartialSum 972 64 109214566524023735 :=
  merge (a := 972) (n := 32) (m := 32) (x := 53316510170540642) (y := 55898056353483093)
    sum972_32 sum1004_32

private theorem sum908_128 : PartialSum 908 128 190592340101841355 :=
  merge (a := 908) (n := 64) (m := 64) (x := 81377773577817620) (y := 109214566524023735)
    sum908_64 sum972_64

private theorem sum780_256 : PartialSum 780 256 228103900790081064 :=
  merge (a := 780) (n := 128) (m := 128) (x := 37511560688239709) (y := 190592340101841355)
    sum780_128 sum908_128

private theorem sum1036_1 : PartialSum 1036 1 1664961677613793 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1037_1 : PartialSum 1037 1 1657655390400281 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1036_2 : PartialSum 1036 2 3322617068014074 :=
  merge (a := 1036) (n := 1) (m := 1) (x := 1664961677613793) (y := 1657655390400281)
    sum1036_1 sum1037_1

private theorem sum1038_1 : PartialSum 1038 1 1650293450620660 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1039_1 : PartialSum 1039 1 1642896542085451 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1038_2 : PartialSum 1038 2 3293189992706111 :=
  merge (a := 1038) (n := 1) (m := 1) (x := 1650293450620660) (y := 1642896542085451)
    sum1038_1 sum1039_1

private theorem sum1036_4 : PartialSum 1036 4 6615807060720185 :=
  merge (a := 1036) (n := 2) (m := 2) (x := 3322617068014074) (y := 3293189992706111)
    sum1036_2 sum1038_2

private theorem sum1040_1 : PartialSum 1040 1 1635446639046438 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1041_1 : PartialSum 1041 1 1627941408562591 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1040_2 : PartialSum 1040 2 3263388047609029 :=
  merge (a := 1040) (n := 1) (m := 1) (x := 1635446639046438) (y := 1627941408562591)
    sum1040_1 sum1041_1

private theorem sum1042_1 : PartialSum 1042 1 1620406648005274 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1043_1 : PartialSum 1043 1 1612817994686612 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1042_2 : PartialSum 1042 2 3233224642691886 :=
  merge (a := 1042) (n := 1) (m := 1) (x := 1620406648005274) (y := 1612817994686612)
    sum1042_1 sum1043_1

private theorem sum1040_4 : PartialSum 1040 4 6496612690300915 :=
  merge (a := 1040) (n := 2) (m := 2) (x := 3263388047609029) (y := 3233224642691886)
    sum1040_2 sum1042_2

private theorem sum1036_8 : PartialSum 1036 8 13112419751021100 :=
  merge (a := 1036) (n := 4) (m := 4) (x := 6615807060720185) (y := 6496612690300915)
    sum1036_4 sum1040_4

private theorem sum1044_1 : PartialSum 1044 1 1605201108674983 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1045_1 : PartialSum 1045 1 1597521362542061 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1044_2 : PartialSum 1044 2 3202722471217044 :=
  merge (a := 1044) (n := 1) (m := 1) (x := 1605201108674983) (y := 1597521362542061)
    sum1044_1 sum1045_1

private theorem sum1046_1 : PartialSum 1046 1 1589814973029459 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1047_1 : PartialSum 1047 1 1582068263796733 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1046_2 : PartialSum 1046 2 3171883236826192 :=
  merge (a := 1046) (n := 1) (m := 1) (x := 1589814973029459) (y := 1582068263796733)
    sum1046_1 sum1047_1

private theorem sum1044_4 : PartialSum 1044 4 6374605708043236 :=
  merge (a := 1044) (n := 2) (m := 2) (x := 3202722471217044) (y := 3171883236826192)
    sum1044_2 sum1046_2

private theorem sum1048_1 : PartialSum 1048 1 1574275447675514 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1049_1 : PartialSum 1049 1 1566443930294011 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1048_2 : PartialSum 1048 2 3140719377969525 :=
  merge (a := 1048) (n := 1) (m := 1) (x := 1574275447675514) (y := 1566443930294011)
    sum1048_1 sum1049_1

private theorem sum1050_1 : PartialSum 1050 1 1558578341887300 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1051_1 : PartialSum 1051 1 1550665293432411 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1050_2 : PartialSum 1050 2 3109243635319711 :=
  merge (a := 1050) (n := 1) (m := 1) (x := 1558578341887300) (y := 1550665293432411)
    sum1050_1 sum1051_1

private theorem sum1048_4 : PartialSum 1048 4 6249963013289236 :=
  merge (a := 1048) (n := 2) (m := 2) (x := 3140719377969525) (y := 3109243635319711)
    sum1048_2 sum1050_2

private theorem sum1044_8 : PartialSum 1044 8 12624568721332472 :=
  merge (a := 1044) (n := 4) (m := 4) (x := 6374605708043236) (y := 6249963013289236)
    sum1044_4 sum1048_4

private theorem sum1036_16 : PartialSum 1036 16 25736988472353572 :=
  merge (a := 1036) (n := 8) (m := 8) (x := 13112419751021100) (y := 12624568721332472)
    sum1036_8 sum1044_8

private theorem sum1052_1 : PartialSum 1052 1 1542719853975874 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1053_1 : PartialSum 1053 1 1534738699395916 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1052_2 : PartialSum 1052 2 3077458553371790 :=
  merge (a := 1052) (n := 1) (m := 1) (x := 1542719853975874) (y := 1534738699395916)
    sum1052_1 sum1053_1

private theorem sum1054_1 : PartialSum 1054 1 1526726759327370 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1055_1 : PartialSum 1055 1 1518670679675957 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1054_2 : PartialSum 1054 2 3045397439003327 :=
  merge (a := 1054) (n := 1) (m := 1) (x := 1526726759327370) (y := 1518670679675957)
    sum1054_1 sum1055_1

private theorem sum1052_4 : PartialSum 1052 4 6122855992375117 :=
  merge (a := 1052) (n := 2) (m := 2) (x := 3077458553371790) (y := 3045397439003327)
    sum1052_2 sum1054_2

private theorem sum1056_1 : PartialSum 1056 1 1510585526806140 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1057_1 : PartialSum 1057 1 1502467721480409 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1056_2 : PartialSum 1056 2 3013053248286549 :=
  merge (a := 1056) (n := 1) (m := 1) (x := 1510585526806140) (y := 1502467721480409)
    sum1056_1 sum1057_1

private theorem sum1058_1 : PartialSum 1058 1 1494322480527253 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1059_1 : PartialSum 1059 1 1486136492870874 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1058_2 : PartialSum 1058 2 2980458973398127 :=
  merge (a := 1058) (n := 1) (m := 1) (x := 1494322480527253) (y := 1486136492870874)
    sum1058_1 sum1059_1

private theorem sum1056_4 : PartialSum 1056 4 5993512221684676 :=
  merge (a := 1056) (n := 2) (m := 2) (x := 3013053248286549) (y := 2980458973398127)
    sum1056_2 sum1058_2

private theorem sum1052_8 : PartialSum 1052 8 12116368214059793 :=
  merge (a := 1052) (n := 4) (m := 4) (x := 6122855992375117) (y := 5993512221684676)
    sum1052_4 sum1056_4

private theorem sum1060_1 : PartialSum 1060 1 1477934302361022 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1061_1 : PartialSum 1061 1 1469693051324081 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1060_2 : PartialSum 1060 2 2947627353685103 :=
  merge (a := 1060) (n := 1) (m := 1) (x := 1477934302361022) (y := 1469693051324081)
    sum1060_1 sum1061_1

private theorem sum1062_1 : PartialSum 1062 1 1461427831095398 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1063_1 : PartialSum 1063 1 1453125364527656 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1062_2 : PartialSum 1062 2 2914553195623054 :=
  merge (a := 1062) (n := 1) (m := 1) (x := 1461427831095398) (y := 1453125364527656)
    sum1062_1 sum1063_1

private theorem sum1060_4 : PartialSum 1060 4 5862180549308157 :=
  merge (a := 1060) (n := 2) (m := 2) (x := 2947627353685103) (y := 2914553195623054)
    sum1060_2 sum1062_2

private theorem sum1064_1 : PartialSum 1064 1 1444809926876354 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1065_1 : PartialSum 1065 1 1436449856499811 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1064_2 : PartialSum 1064 2 2881259783376165 :=
  merge (a := 1064) (n := 1) (m := 1) (x := 1444809926876354) (y := 1436449856499811)
    sum1064_1 sum1065_1

private theorem sum1066_1 : PartialSum 1066 1 1428087646309424 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1067_1 : PartialSum 1067 1 1419682617133822 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1066_2 : PartialSum 1066 2 2847770263443246 :=
  merge (a := 1066) (n := 1) (m := 1) (x := 1428087646309424) (y := 1419682617133822)
    sum1066_1 sum1067_1

private theorem sum1064_4 : PartialSum 1064 4 5729030046819411 :=
  merge (a := 1064) (n := 2) (m := 2) (x := 2881259783376165) (y := 2847770263443246)
    sum1064_2 sum1066_2

private theorem sum1060_8 : PartialSum 1060 8 11591210596127568 :=
  merge (a := 1060) (n := 4) (m := 4) (x := 5862180549308157) (y := 5729030046819411)
    sum1060_4 sum1064_4

private theorem sum1052_16 : PartialSum 1052 16 23707578810187361 :=
  merge (a := 1052) (n := 8) (m := 8) (x := 12116368214059793) (y := 11591210596127568)
    sum1052_8 sum1060_8

private theorem sum1036_32 : PartialSum 1036 32 49444567282540933 :=
  merge (a := 1036) (n := 16) (m := 16) (x := 25736988472353572) (y := 23707578810187361)
    sum1036_16 sum1052_16

private theorem sum1068_1 : PartialSum 1068 1 1411267954784334 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1069_1 : PartialSum 1069 1 1402812608800479 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1068_2 : PartialSum 1068 2 2814080563584813 :=
  merge (a := 1068) (n := 1) (m := 1) (x := 1411267954784334) (y := 1402812608800479)
    sum1068_1 sum1069_1

private theorem sum1070_1 : PartialSum 1070 1 1394358249210016 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1071_1 : PartialSum 1071 1 1385865057158265 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1070_2 : PartialSum 1070 2 2780223306368281 :=
  merge (a := 1070) (n := 1) (m := 1) (x := 1394358249210016) (y := 1385865057158265)
    sum1070_1 sum1071_1

private theorem sum1068_4 : PartialSum 1068 4 5594303869953094 :=
  merge (a := 1068) (n := 2) (m := 2) (x := 2814080563584813) (y := 2780223306368281)
    sum1068_2 sum1070_2

private theorem sum1072_2 : PartialSum 1072 2 2746203720731323 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1074_2 : PartialSum 1074 2 2712036371237205 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1072_4 : PartialSum 1072 4 5458240091968528 :=
  merge (a := 1072) (n := 2) (m := 2) (x := 2746203720731323) (y := 2712036371237205)
    sum1072_2 sum1074_2

private theorem sum1068_8 : PartialSum 1068 8 11052543961921622 :=
  merge (a := 1068) (n := 4) (m := 4) (x := 5594303869953094) (y := 5458240091968528)
    sum1068_4 sum1072_4

private theorem sum1076_2 : PartialSum 1076 2 2677743842768851 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1078_2 : PartialSum 1078 2 2643323887477961 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1076_4 : PartialSum 1076 4 5321067730246812 :=
  merge (a := 1076) (n := 2) (m := 2) (x := 2677743842768851) (y := 2643323887477961)
    sum1076_2 sum1078_2

private theorem sum1080_2 : PartialSum 1080 2 2608807293795357 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1082_2 : PartialSum 1082 2 2574192273921026 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1080_4 : PartialSum 1080 4 5182999567716383 :=
  merge (a := 1080) (n := 2) (m := 2) (x := 2608807293795357) (y := 2574192273921026)
    sum1080_2 sum1082_2

private theorem sum1076_8 : PartialSum 1076 8 10504067297963195 :=
  merge (a := 1076) (n := 4) (m := 4) (x := 5321067730246812) (y := 5182999567716383)
    sum1076_4 sum1080_4

private theorem sum1068_16 : PartialSum 1068 16 21556611259884817 :=
  merge (a := 1068) (n := 8) (m := 8) (x := 11052543961921622) (y := 10504067297963195)
    sum1068_8 sum1076_8

private theorem sum1084_2 : PartialSum 1084 2 2539508970714673 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1086_2 : PartialSum 1086 2 2504771247827461 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1084_4 : PartialSum 1084 4 5044280218542134 :=
  merge (a := 1084) (n := 2) (m := 2) (x := 2539508970714673) (y := 2504771247827461)
    sum1084_2 sum1086_2

private theorem sum1088_2 : PartialSum 1088 2 2469985070984926 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1090_2 : PartialSum 1090 2 2435157145068744 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1088_4 : PartialSum 1088 4 4905142216053670 :=
  merge (a := 1088) (n := 2) (m := 2) (x := 2469985070984926) (y := 2435157145068744)
    sum1088_2 sum1090_2

private theorem sum1084_8 : PartialSum 1084 8 9949422434595804 :=
  merge (a := 1084) (n := 4) (m := 4) (x := 5044280218542134) (y := 4905142216053670)
    sum1084_4 sum1088_4

private theorem sum1092_2 : PartialSum 1092 2 2400323264717582 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1094_2 : PartialSum 1094 2 2365474729062493 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1092_4 : PartialSum 1092 4 4765797993780075 :=
  merge (a := 1092) (n := 2) (m := 2) (x := 2400323264717582) (y := 2365474729062493)
    sum1092_2 sum1094_2

private theorem sum1096_2 : PartialSum 1096 2 2330646165006393 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1098_2 : PartialSum 1098 2 2295829230315949 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1096_4 : PartialSum 1096 4 4626475395322342 :=
  merge (a := 1096) (n := 2) (m := 2) (x := 2330646165006393) (y := 2295829230315949)
    sum1096_2 sum1098_2

private theorem sum1092_8 : PartialSum 1092 8 9392273389102417 :=
  merge (a := 1092) (n := 4) (m := 4) (x := 4765797993780075) (y := 4626475395322342)
    sum1092_4 sum1096_4

private theorem sum1084_16 : PartialSum 1084 16 19341695823698221 :=
  merge (a := 1084) (n := 8) (m := 8) (x := 9949422434595804) (y := 9392273389102417)
    sum1084_8 sum1092_8

private theorem sum1068_32 : PartialSum 1068 32 40898307083583038 :=
  merge (a := 1068) (n := 16) (m := 16) (x := 21556611259884817) (y := 19341695823698221)
    sum1068_16 sum1084_16

private theorem sum1036_64 : PartialSum 1036 64 90342874366123971 :=
  merge (a := 1036) (n := 32) (m := 32) (x := 49444567282540933) (y := 40898307083583038)
    sum1036_32 sum1068_32

private theorem sum1100_2 : PartialSum 1100 2 2261043336513373 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1102_2 : PartialSum 1102 2 2226307378029493 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1100_4 : PartialSum 1100 4 4487350714542866 :=
  merge (a := 1100) (n := 2) (m := 2) (x := 2261043336513373) (y := 2226307378029493)
    sum1100_2 sum1102_2

private theorem sum1104_2 : PartialSum 1104 2 2191626862258904 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1106_2 : PartialSum 1106 2 2157014414558128 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1104_4 : PartialSum 1104 4 4348641276817032 :=
  merge (a := 1104) (n := 2) (m := 2) (x := 2191626862258904) (y := 2157014414558128)
    sum1104_2 sum1106_2

private theorem sum1100_8 : PartialSum 1100 8 8835991991359898 :=
  merge (a := 1100) (n := 4) (m := 4) (x := 4487350714542866) (y := 4348641276817032)
    sum1100_4 sum1104_4

private theorem sum1108_2 : PartialSum 1108 2 2122488445773073 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1110_2 : PartialSum 1110 2 2088060719272512 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1108_4 : PartialSum 1108 4 4210549165045585 :=
  merge (a := 1108) (n := 2) (m := 2) (x := 2122488445773073) (y := 2088060719272512)
    sum1108_2 sum1110_2

private theorem sum1112_2 : PartialSum 1112 2 2053730419399675 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1114_2 : PartialSum 1114 2 2019503810614995 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1112_4 : PartialSum 1112 4 4073234230014670 :=
  merge (a := 1112) (n := 2) (m := 2) (x := 2053730419399675) (y := 2019503810614995)
    sum1112_2 sum1114_2

private theorem sum1108_8 : PartialSum 1108 8 8283783395060255 :=
  merge (a := 1108) (n := 4) (m := 4) (x := 4210549165045585) (y := 4073234230014670)
    sum1108_4 sum1112_4

private theorem sum1100_16 : PartialSum 1100 16 17119775386420153 :=
  merge (a := 1100) (n := 8) (m := 8) (x := 8835991991359898) (y := 8283783395060255)
    sum1100_8 sum1108_8

private theorem sum1116_2 : PartialSum 1116 2 1985398339353912 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1118_2 : PartialSum 1118 2 1951418471803112 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1116_4 : PartialSum 1116 4 3936816811157024 :=
  merge (a := 1116) (n := 2) (m := 2) (x := 1985398339353912) (y := 1951418471803112)
    sum1116_2 sum1118_2

private theorem sum1120_2 : PartialSum 1120 2 1917575716296460 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1122_2 : PartialSum 1122 2 1883881969319353 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1120_4 : PartialSum 1120 4 3801457685615813 :=
  merge (a := 1120) (n := 2) (m := 2) (x := 1917575716296460) (y := 1883881969319353)
    sum1120_2 sum1122_2

private theorem sum1116_8 : PartialSum 1116 8 7738274496772837 :=
  merge (a := 1116) (n := 4) (m := 4) (x := 3936816811157024) (y := 3801457685615813)
    sum1116_4 sum1120_4

private theorem sum1124_2 : PartialSum 1124 2 1850353879117505 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1126_2 : PartialSum 1126 2 1816991820169203 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1124_4 : PartialSum 1124 4 3667345699286708 :=
  merge (a := 1124) (n := 2) (m := 2) (x := 1850353879117505) (y := 1816991820169203)
    sum1124_2 sum1126_2

private theorem sum1128_2 : PartialSum 1128 2 1783817330808014 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1130_2 : PartialSum 1130 2 1750835799170140 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1128_4 : PartialSum 1128 4 3534653129978154 :=
  merge (a := 1128) (n := 2) (m := 2) (x := 1783817330808014) (y := 1750835799170140)
    sum1128_2 sum1130_2

private theorem sum1124_8 : PartialSum 1124 8 7201998829264862 :=
  merge (a := 1124) (n := 4) (m := 4) (x := 3667345699286708) (y := 3534653129978154)
    sum1124_4 sum1128_4

private theorem sum1116_16 : PartialSum 1116 16 14940273326037699 :=
  merge (a := 1116) (n := 8) (m := 8) (x := 7738274496772837) (y := 7201998829264862)
    sum1116_8 sum1124_8

private theorem sum1100_32 : PartialSum 1100 32 32060048712457852 :=
  merge (a := 1100) (n := 16) (m := 16) (x := 17119775386420153) (y := 14940273326037699)
    sum1100_16 sum1116_16

private theorem sum1132_2 : PartialSum 1132 2 1718057379677786 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1134_2 : PartialSum 1134 2 1685490273917316 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1132_4 : PartialSum 1132 4 3403547653595102 :=
  merge (a := 1132) (n := 2) (m := 2) (x := 1718057379677786) (y := 1685490273917316)
    sum1132_2 sum1134_2

private theorem sum1136_2 : PartialSum 1136 2 1653148057297293 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1138_2 : PartialSum 1138 2 1621031090918461 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1136_4 : PartialSum 1136 4 3274179148215754 :=
  merge (a := 1136) (n := 2) (m := 2) (x := 1653148057297293) (y := 1621031090918461)
    sum1136_2 sum1138_2

private theorem sum1132_8 : PartialSum 1132 8 6677726801810856 :=
  merge (a := 1132) (n := 4) (m := 4) (x := 3403547653595102) (y := 3274179148215754)
    sum1132_4 sum1136_4

private theorem sum1140_2 : PartialSum 1140 2 1589158424198774 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1142_2 : PartialSum 1142 2 1557530407488437 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1140_4 : PartialSum 1140 4 3146688831687211 :=
  merge (a := 1140) (n := 2) (m := 2) (x := 1589158424198774) (y := 1557530407488437)
    sum1140_2 sum1142_2

private theorem sum1144_2 : PartialSum 1144 2 1526169518461572 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1146_2 : PartialSum 1146 2 1495071369680675 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1144_4 : PartialSum 1144 4 3021240888142247 :=
  merge (a := 1144) (n := 2) (m := 2) (x := 1526169518461572) (y := 1495071369680675)
    sum1144_2 sum1146_2

private theorem sum1140_8 : PartialSum 1140 8 6167929719829458 :=
  merge (a := 1140) (n := 4) (m := 4) (x := 3146688831687211) (y := 3021240888142247)
    sum1140_4 sum1144_4

private theorem sum1132_16 : PartialSum 1132 16 12845656521640314 :=
  merge (a := 1132) (n := 8) (m := 8) (x := 6677726801810856) (y := 6167929719829458)
    sum1132_8 sum1140_8

private theorem sum1148_2 : PartialSum 1148 2 1464249009028619 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1150_2 : PartialSum 1150 2 1433713208319168 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1148_4 : PartialSum 1148 4 2897962217347787 :=
  merge (a := 1148) (n := 2) (m := 2) (x := 1464249009028619) (y := 1433713208319168)
    sum1148_2 sum1150_2

private theorem sum1152_4 : PartialSum 1152 4 2776979018191860 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1148_8 : PartialSum 1148 8 5674941235539647 :=
  merge (a := 1148) (n := 4) (m := 4) (x := 2897962217347787) (y := 2776979018191860)
    sum1148_4 sum1152_4

private theorem sum1156_4 : PartialSum 1156 4 2658393174190205 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1160_4 : PartialSum 1160 4 2542332635564770 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1156_8 : PartialSum 1156 8 5200725809754975 :=
  merge (a := 1156) (n := 4) (m := 4) (x := 2658393174190205) (y := 2542332635564770)
    sum1156_4 sum1160_4

private theorem sum1148_16 : PartialSum 1148 16 10875667045294622 :=
  merge (a := 1148) (n := 8) (m := 8) (x := 5674941235539647) (y := 5200725809754975)
    sum1148_8 sum1156_8

private theorem sum1132_32 : PartialSum 1132 32 23721323566934936 :=
  merge (a := 1132) (n := 16) (m := 16) (x := 12845656521640314) (y := 10875667045294622)
    sum1132_16 sum1148_16

private theorem sum1100_64 : PartialSum 1100 64 55781372279392788 :=
  merge (a := 1100) (n := 32) (m := 32) (x := 32060048712457852) (y := 23721323566934936)
    sum1100_32 sum1132_32

private theorem sum1036_128 : PartialSum 1036 128 146124246645516759 :=
  merge (a := 1036) (n := 64) (m := 64) (x := 90342874366123971) (y := 55781372279392788)
    sum1036_64 sum1100_64

private theorem sum1164_4 : PartialSum 1164 4 2428910671711064 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1168_4 : PartialSum 1168 4 2318211099345295 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1164_8 : PartialSum 1164 8 4747121771056359 :=
  merge (a := 1164) (n := 4) (m := 4) (x := 2428910671711064) (y := 2318211099345295)
    sum1164_4 sum1168_4

private theorem sum1172_4 : PartialSum 1172 4 2210318527983785 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1176_4 : PartialSum 1176 4 2105320513621892 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1172_8 : PartialSum 1172 8 4315639041605677 :=
  merge (a := 1172) (n := 4) (m := 4) (x := 2210318527983785) (y := 2105320513621892)
    sum1172_4 sum1176_4

private theorem sum1164_16 : PartialSum 1164 16 9062760812662036 :=
  merge (a := 1164) (n := 8) (m := 8) (x := 4747121771056359) (y := 4315639041605677)
    sum1164_8 sum1172_8

private theorem sum1180_4 : PartialSum 1180 4 2003304167158070 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1184_4 : PartialSum 1184 4 1904331701002066 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1180_8 : PartialSum 1180 8 3907635868160136 :=
  merge (a := 1180) (n := 4) (m := 4) (x := 2003304167158070) (y := 1904331701002066)
    sum1180_4 sum1184_4

private theorem sum1188_4 : PartialSum 1188 4 1808452444448064 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1192_4 : PartialSum 1192 4 1715730819963574 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1188_8 : PartialSum 1188 8 3524183264411638 :=
  merge (a := 1188) (n := 4) (m := 4) (x := 1808452444448064) (y := 1715730819963574)
    sum1188_4 sum1192_4

private theorem sum1180_16 : PartialSum 1180 16 7431819132571774 :=
  merge (a := 1180) (n := 8) (m := 8) (x := 3907635868160136) (y := 3524183264411638)
    sum1180_8 sum1188_8

private theorem sum1164_32 : PartialSum 1164 32 16494579945233810 :=
  merge (a := 1164) (n := 16) (m := 16) (x := 9062760812662036) (y := 7431819132571774)
    sum1164_16 sum1180_16

private theorem sum1196_4 : PartialSum 1196 4 1626213427386628 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1200_4 : PartialSum 1200 4 1539643501881490 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1196_8 : PartialSum 1196 8 3165856929268118 :=
  merge (a := 1196) (n := 4) (m := 4) (x := 1626213427386628) (y := 1539643501881490)
    sum1196_4 sum1200_4

private theorem sum1204_8 : PartialSum 1204 8 2827472984451362 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum1196_16 : PartialSum 1196 16 5993329913719480 :=
  merge (a := 1196) (n := 8) (m := 8) (x := 3165856929268118) (y := 2827472984451362)
    sum1196_8 sum1204_8

private theorem sum1212_8 : PartialSum 1212 8 2504456402972724 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum1220_8 : PartialSum 1220 8 2197290589262091 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum1212_16 : PartialSum 1212 16 4701746992234815 :=
  merge (a := 1212) (n := 8) (m := 8) (x := 2504456402972724) (y := 2197290589262091)
    sum1212_8 sum1220_8

private theorem sum1196_32 : PartialSum 1196 32 10695076905954295 :=
  merge (a := 1196) (n := 16) (m := 16) (x := 5993329913719480) (y := 4701746992234815)
    sum1196_16 sum1212_16

private theorem sum1164_64 : PartialSum 1164 64 27189656851188105 :=
  merge (a := 1164) (n := 32) (m := 32) (x := 16494579945233810) (y := 10695076905954295)
    sum1164_32 sum1196_32

private theorem sum1228_8 : PartialSum 1228 8 1906708592754386 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum1236_8 : PartialSum 1236 8 1633465768216917 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum1228_16 : PartialSum 1228 16 3540174360971303 :=
  merge (a := 1228) (n := 8) (m := 8) (x := 1906708592754386) (y := 1633465768216917)
    sum1228_8 sum1236_8

private theorem sum1244_16 : PartialSum 1244 16 2520454626287700 :=
  partialSum (d := 4) (by decide +kernel)

private theorem sum1228_32 : PartialSum 1228 32 6060628987259003 :=
  merge (a := 1228) (n := 16) (m := 16) (x := 3540174360971303) (y := 2520454626287700)
    sum1228_16 sum1244_16

private theorem sum1260_32 : PartialSum 1260 32 2614406475872078 :=
  partialSum (d := 5) (by decide +kernel)

private theorem sum1228_64 : PartialSum 1228 64 8675035463131081 :=
  merge (a := 1228) (n := 32) (m := 32) (x := 6060628987259003) (y := 2614406475872078)
    sum1228_32 sum1260_32

private theorem sum1164_128 : PartialSum 1164 128 35864692314319186 :=
  merge (a := 1164) (n := 64) (m := 64) (x := 27189656851188105) (y := 8675035463131081)
    sum1164_64 sum1228_64

private theorem sum1036_256 : PartialSum 1036 256 181988938959835945 :=
  merge (a := 1036) (n := 128) (m := 128) (x := 146124246645516759) (y := 35864692314319186)
    sum1036_128 sum1164_128

private theorem sum780_512 : PartialSum 780 512 410092839749917009 :=
  merge (a := 780) (n := 256) (m := 256) (x := 228103900790081064) (y := 181988938959835945)
    sum780_256 sum1036_256

private theorem sum1292_32 : PartialSum 1292 32 567099293203794 :=
  partialSum (d := 5) (by decide +kernel)

private theorem sum1324_8 : PartialSum 1324 8 5436773142501 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum1332_1 : PartialSum 1332 1 0 :=
  partialSum (d := 0) (by decide +kernel)

private theorem sum1324_9 : PartialSum 1324 9 5436773142501 :=
  merge (a := 1324) (n := 8) (m := 1) (x := 5436773142501) (y := 0)
    sum1324_8 sum1332_1

private theorem sum1292_41 : PartialSum 1292 41 572536066346295 :=
  merge (a := 1292) (n := 32) (m := 9) (x := 567099293203794) (y := 5436773142501)
    sum1292_32 sum1324_9

private theorem sum780_553 : PartialSum 780 553 410665375816263304 :=
  merge (a := 780) (n := 512) (m := 41) (x := 410092839749917009) (y := 572536066346295)
    sum780_512 sum1292_41

theorem value_total : (∑ i ∈ Finset.range 553, value (780+i)) = 410665375816263304 :=
  sum780_553

end LargeFactors.Projection.Numerical.TripleGrid
