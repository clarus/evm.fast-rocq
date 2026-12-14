From Galette Require Import Base.
From Candidate Require Import Accounting.
Open Scope N_scope.
Definition floorAt : reserve := fun x => (if x <? 349568 then
 (if x <? 187648 then
 (if x <? 21132 then
 (if x <? 7660 then
 (if x <? 6728 then
 (if x <? 6400 then
 (if x =? 936 then 6 else 0) else
 (if x <? 6440 then
 (if x =? 6400 then 26 else 0) else
 (if x =? 6440 then 32 else 0))) else
 (if x <? 6764 then
 (if x =? 6728 then 19 else 0) else
 (if x <? 7608 then
 (if x =? 6764 then 25 else 0) else
 (if x =? 7608 then 33 else 0)))) else
 (if x <? 19628 then
 (if x <? 10436 then
 (if x =? 7660 then 39 else 0) else
 (if x <? 19420 then
 (if x =? 10436 then 2 else 0) else
 (if x =? 19420 then 207 else 0))) else
 (if x <? 20620 then
 (if x <? 20428 then
 (if x =? 19628 then 179 else 0) else
 (if x =? 20428 then 42 else 0)) else
 (if x <? 20860 then
 (if x =? 20620 then 20 else 0) else
 (if x =? 20860 then 14 else 0))))) else
 (if x <? 86856 then
 (if x <? 52184 then
 (if x <? 21852 then
 (if x =? 21132 then 21 else 0) else
 (if x <? 21924 then
 (if x =? 21852 then 417 else 0) else
 (if x =? 21924 then 388 else 0))) else
 (if x <? 86256 then
 (if x =? 52184 then 4971 else 0) else
 (if x <? 86312 then
 (if x =? 86256 then 371 else 0) else
 (if x =? 86312 then 398 else 0)))) else
 (if x <? 120572 then
 (if x <? 99332 then
 (if x =? 86856 then 231 else 0) else
 (if x <? 103156 then
 (if x =? 99332 then 9 else 0) else
 (if x =? 103156 then 2042 else 0))) else
 (if x <? 172604 then
 (if x <? 121012 then
 (if x =? 120572 then 298 else 0) else
 (if x =? 121012 then 304 else 0)) else
 (if x <? 176672 then
 (if x =? 172604 then 7534 else 0) else
 (if x =? 176672 then 7523 else 0)))))) else
 (if x <? 279512 then
 (if x <? 254320 then
 (if x <? 197652 then
 (if x <? 192100 then
 (if x =? 187648 then 1439 else 0) else
 (if x <? 196728 then
 (if x =? 192100 then 1774 else 0) else
 (if x =? 196728 then 49854 else 0))) else
 (if x <? 231848 then
 (if x =? 197652 then 32628 else 0) else
 (if x <? 248644 then
 (if x =? 231848 then 4018 else 0) else
 (if x =? 248644 then 628 else 0)))) else
 (if x <? 263292 then
 (if x <? 256860 then
 (if x =? 254320 then 1875 else 0) else
 (if x <? 261168 then
 (if x =? 256860 then 2042 else 0) else
 (if x =? 261168 then 1404 else 0))) else
 (if x <? 265352 then
 (if x <? 264020 then
 (if x =? 263292 then 228 else 0) else
 (if x =? 264020 then 62 else 0)) else
 (if x <? 269304 then
 (if x =? 265352 then 708 else 0) else
 (if x =? 269304 then 1414 else 0))))) else
 (if x <? 340024 then
 (if x <? 327792 then
 (if x <? 294996 then
 (if x =? 279512 then 255 else 0) else
 (if x <? 325900 then
 (if x =? 294996 then 8 else 0) else
 (if x =? 325900 then 322 else 0))) else
 (if x <? 337392 then
 (if x <? 332916 then
 (if x =? 327792 then 327 else 0) else
 (if x =? 332916 then 84 else 0)) else
 (if x <? 337788 then
 (if x =? 337392 then 37331 else 0) else
 (if x =? 337788 then 2 else 0)))) else
 (if x <? 344800 then
 (if x <? 340668 then
 (if x =? 340024 then 17 else 0) else
 (if x <? 340716 then
 (if x =? 340668 then 119 else 0) else
 (if x =? 340716 then 239 else 0))) else
 (if x <? 346336 then
 (if x <? 345760 then
 (if x =? 344800 then 667 else 0) else
 (if x =? 345760 then 3460 else 0)) else
 (if x <? 347980 then
 (if x =? 346336 then 2069 else 0) else
 (if x =? 347980 then 1167 else 0))))))) else
 (if x <? 841640 then
 (if x <? 533188 then
 (if x <? 483028 then
 (if x <? 356668 then
 (if x <? 353428 then
 (if x =? 349568 then 1016 else 0) else
 (if x <? 354732 then
 (if x =? 353428 then 1187 else 0) else
 (if x =? 354732 then 7 else 0))) else
 (if x <? 404460 then
 (if x =? 356668 then 274 else 0) else
 (if x <? 437100 then
 (if x =? 404460 then 1023 else 0) else
 (if x =? 437100 then 902 else 0)))) else
 (if x <? 531772 then
 (if x <? 524660 then
 (if x =? 483028 then 2077 else 0) else
 (if x <? 526876 then
 (if x =? 524660 then 399 else 0) else
 (if x =? 526876 then 807 else 0))) else
 (if x <? 532164 then
 (if x <? 532008 then
 (if x =? 531772 then 13 else 0) else
 (if x =? 532008 then 26 else 0)) else
 (if x <? 532980 then
 (if x =? 532164 then 16 else 0) else
 (if x =? 532980 then 216 else 0))))) else
 (if x <? 547768 then
 (if x <? 534444 then
 (if x <? 534000 then
 (if x =? 533188 then 188 else 0) else
 (if x <? 534188 then
 (if x =? 534000 then 50 else 0) else
 (if x =? 534188 then 27 else 0))) else
 (if x <? 534728 then
 (if x =? 534444 then 15 else 0) else
 (if x <? 535732 then
 (if x =? 534728 then 21 else 0) else
 (if x =? 535732 then 66 else 0)))) else
 (if x <? 600860 then
 (if x <? 553104 then
 (if x =? 547768 then 147 else 0) else
 (if x <? 599700 then
 (if x =? 553104 then 155 else 0) else
 (if x =? 599700 then 2826 else 0))) else
 (if x <? 724964 then
 (if x <? 635848 then
 (if x =? 600860 then 247 else 0) else
 (if x =? 635848 then 3026 else 0)) else
 (if x <? 725640 then
 (if x =? 724964 then 264 else 0) else
 (if x =? 725640 then 248 else 0)))))) else
 (if x <? 940852 then
 (if x <? 910212 then
 (if x <? 901152 then
 (if x <? 847364 then
 (if x =? 841640 then 111588 else 0) else
 (if x <? 880220 then
 (if x =? 847364 then 197046 else 0) else
 (if x =? 880220 then 12257797 else 0))) else
 (if x <? 901332 then
 (if x =? 901152 then 1163 else 0) else
 (if x <? 909348 then
 (if x =? 901332 then 1155 else 0) else
 (if x =? 909348 then 15 else 0)))) else
 (if x <? 926000 then
 (if x <? 911432 then
 (if x =? 910212 then 1112 else 0) else
 (if x <? 916852 then
 (if x =? 911432 then 585 else 0) else
 (if x =? 916852 then 19 else 0))) else
 (if x <? 934712 then
 (if x <? 931076 then
 (if x =? 926000 then 6305 else 0) else
 (if x =? 931076 then 4193 else 0)) else
 (if x <? 938852 then
 (if x =? 934712 then 368 else 0) else
 (if x =? 938852 then 14602 else 0))))) else
 (if x <? 961716 then
 (if x <? 953956 then
 (if x <? 946684 then
 (if x =? 940852 then 131 else 0) else
 (if x <? 952620 then
 (if x =? 946684 then 10543 else 0) else
 (if x =? 952620 then 52621485 else 0))) else
 (if x <? 956532 then
 (if x <? 956112 then
 (if x =? 953956 then 259 else 0) else
 (if x =? 956112 then 52614228 else 0)) else
 (if x <? 957088 then
 (if x =? 956532 then 52614230 else 0) else
 (if x =? 957088 then 52613388 else 0)))) else
 (if x <? 964744 then
 (if x <? 962168 then
 (if x =? 961716 then 56467 else 0) else
 (if x <? 963304 then
 (if x =? 962168 then 56380 else 0) else
 (if x =? 963304 then 26245 else 0))) else
 (if x <? 970540 then
 (if x <? 966936 then
 (if x =? 964744 then 28358 else 0) else
 (if x =? 966936 then 2588 else 0)) else
 (if x <? 975844 then
 (if x =? 970540 then 157543469 else 0) else
 (if x =? 975844 then 315718824 else 0)))))))).
