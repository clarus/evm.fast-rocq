From Galette Require Import Base.
From Candidate Require Import Intervals.
Open Scope N_scope.
Definition rates : Bounds := fun x => (if x <? 358100 then
 (if x <? 207640 then
 (if x <? 93672 then
 (if x <? 11836 then
 (if x <? 9372 then
 (if x <? 6312 then
 (if x <? 5440 then
 (if x <? 4968 then
 (if x <? 4700 then
 (if x =? 1820 then Some 316641818 else None) else
 (if x <? 4872 then
 (if x =? 4700 then Some 37 else None) else
 (if x =? 4872 then Some 24 else None))) else
 (if x <? 5392 then
 (if x =? 4968 then Some 163 else None) else
 (if x <? 5412 then
 (if x =? 5392 then Some 5 else None) else
 (if x =? 5412 then Some 7 else None)))) else
 (if x <? 5884 then
 (if x <? 5836 then
 (if x =? 5440 then Some 156 else None) else
 (if x <? 5856 then
 (if x =? 5836 then Some 5 else None) else
 (if x =? 5856 then Some 7 else None))) else
 (if x <? 6264 then
 (if x =? 5884 then Some 153 else None) else
 (if x <? 6284 then
 (if x =? 6264 then Some 5 else None) else
 (if x =? 6284 then Some 7 else None))))) else
 (if x <? 8212 then
 (if x <? 7976 then
 (if x <? 6648 then
 (if x =? 6312 then Some 47 else None) else
 (if x <? 6936 then
 (if x =? 6648 then Some 38 else None) else
 (if x =? 6936 then Some 70 else None))) else
 (if x <? 8036 then
 (if x =? 7976 then Some 9 else None) else
 (if x <? 8092 then
 (if x =? 8036 then Some 14 else None) else
 (if x =? 8092 then Some 30 else None)))) else
 (if x <? 8560 then
 (if x <? 8268 then
 (if x =? 8212 then Some 14 else None) else
 (if x <? 8420 then
 (if x =? 8268 then Some 38 else None) else
 (if x =? 8420 then Some 73 else None))) else
 (if x <? 8880 then
 (if x <? 8608 then
 (if x =? 8560 then Some 12 else None) else
 (if x =? 8608 then Some 81 else None)) else
 (if x <? 8928 then
 (if x =? 8880 then Some 12 else None) else
 (if x =? 8928 then Some 87 else None)))))) else
 (if x <? 10704 then
 (if x <? 10272 then
 (if x <? 9820 then
 (if x <? 9732 then
 (if x =? 9372 then Some 272 else None) else
 (if x <? 9804 then
 (if x =? 9732 then Some 14 else None) else
 (if x =? 9804 then Some 3 else None))) else
 (if x <? 9836 then
 (if x =? 9820 then Some 3 else None) else
 (if x <? 10128 then
 (if x =? 9836 then Some 92 else None) else
 (if x =? 10128 then Some 122 else None)))) else
 (if x <? 10652 then
 (if x <? 10412 then
 (if x =? 10272 then Some 121 else None) else
 (if x <? 10456 then
 (if x =? 10412 then Some 8 else None) else
 (if x =? 10456 then Some 205 else None))) else
 (if x <? 10668 then
 (if x =? 10652 then Some 4 else None) else
 (if x <? 10672 then
 (if x =? 10668 then Some 1 else None) else
 (if x =? 10672 then Some 6 else None))))) else
 (if x <? 11208 then
 (if x <? 11008 then
 (if x <? 10740 then
 (if x =? 10704 then Some 7 else None) else
 (if x <? 10808 then
 (if x =? 10740 then Some 10 else None) else
 (if x =? 10808 then Some 50 else None))) else
 (if x <? 11060 then
 (if x =? 11008 then Some 11 else None) else
 (if x <? 11156 then
 (if x =? 11060 then Some 7 else None) else
 (if x =? 11156 then Some 20 else None)))) else
 (if x <? 11756 then
 (if x <? 11304 then
 (if x =? 11208 then Some 7 else None) else
 (if x <? 11356 then
 (if x =? 11304 then Some 20 else None) else
 (if x =? 11356 then Some 94 else None))) else
 (if x <? 11796 then
 (if x <? 11776 then
 (if x =? 11756 then Some 5 else None) else
 (if x =? 11776 then Some 5 else None)) else
 (if x <? 11816 then
 (if x =? 11796 then Some 5 else None) else
 (if x =? 11816 then Some 5 else None))))))) else
 (if x <? 27076 then
 (if x <? 18656 then
 (if x <? 14152 then
 (if x <? 12180 then
 (if x <? 11948 then
 (if x =? 11836 then Some 28 else None) else
 (if x <? 12056 then
 (if x =? 11948 then Some 27 else None) else
 (if x =? 12056 then Some 31 else None))) else
 (if x <? 12320 then
 (if x =? 12180 then Some 35 else None) else
 (if x <? 12564 then
 (if x =? 12320 then Some 61 else None) else
 (if x =? 12564 then Some 677 else None)))) else
 (if x <? 18324 then
 (if x <? 17980 then
 (if x =? 14152 then Some 1796 else None) else
 (if x <? 18228 then
 (if x =? 17980 then Some 57 else None) else
 (if x =? 18228 then Some 18 else None))) else
 (if x <? 18520 then
 (if x =? 18324 then Some 49 else None) else
 (if x <? 18592 then
 (if x =? 18520 then Some 18 else None) else
 (if x =? 18592 then Some 11 else None))))) else
 (if x <? 23492 then
 (if x <? 23176 then
 (if x <? 21264 then
 (if x =? 18656 then Some 346 else None) else
 (if x <? 22068 then
 (if x =? 21264 then Some 610 else None) else
 (if x =? 22068 then Some 868 else None))) else
 (if x <? 23320 then
 (if x =? 23176 then Some 898 else None) else
 (if x <? 23472 then
 (if x =? 23320 then Some 900 else None) else
 (if x =? 23472 then Some 40 else None)))) else
 (if x <? 25228 then
 (if x <? 24100 then
 (if x =? 23492 then Some 1137 else None) else
 (if x <? 24708 then
 (if x =? 24100 then Some 1138 else None) else
 (if x =? 24708 then Some 175 else None))) else
 (if x <? 26468 then
 (if x <? 26312 then
 (if x =? 25228 then Some 2026 else None) else
 (if x =? 26312 then Some 33 else None)) else
 (if x <? 26928 then
 (if x =? 26468 then Some 72 else None) else
 (if x =? 26928 then Some 103 else None)))))) else
 (if x <? 51844 then
 (if x <? 30392 then
 (if x <? 28912 then
 (if x <? 28424 then
 (if x =? 27076 then Some 1713 else None) else
 (if x <? 28668 then
 (if x =? 28424 then Some 52 else None) else
 (if x =? 28668 then Some 52 else None))) else
 (if x <? 29520 then
 (if x =? 28912 then Some 225 else None) else
 (if x <? 30172 then
 (if x =? 29520 then Some 249 else None) else
 (if x =? 30172 then Some 55 else None)))) else
 (if x <? 32796 then
 (if x <? 31148 then
 (if x =? 30392 then Some 281 else None) else
 (if x <? 32292 then
 (if x =? 31148 then Some 465 else None) else
 (if x =? 32292 then Some 208 else None))) else
 (if x <? 33272 then
 (if x <? 33092 then
 (if x =? 32796 then Some 391 else None) else
 (if x =? 33092 then Some 45 else None)) else
 (if x <? 51600 then
 (if x =? 33272 then Some 4580 else None) else
 (if x =? 51600 then Some 57 else None))))) else
 (if x <? 87580 then
 (if x <? 84200 then
 (if x <? 53120 then
 (if x =? 51844 then Some 9669 else None) else
 (if x <? 83024 then
 (if x =? 53120 then Some 7474 else None) else
 (if x =? 83024 then Some 771 else None))) else
 (if x <? 86072 then
 (if x =? 84200 then Some 378 else None) else
 (if x <? 86444 then
 (if x =? 86072 then Some 415 else None) else
 (if x =? 86444 then Some 768 else None)))) else
 (if x <? 90232 then
 (if x <? 87592 then
 (if x =? 87580 then Some 3 else None) else
 (if x <? 87860 then
 (if x =? 87592 then Some 56 else None) else
 (if x =? 87860 then Some 1218 else None))) else
 (if x <? 92516 then
 (if x <? 90552 then
 (if x =? 90232 then Some 1285 else None) else
 (if x =? 90552 then Some 241 else None)) else
 (if x <? 93132 then
 (if x =? 92516 then Some 497 else None) else
 (if x =? 93132 then Some 591 else None)))))))) else
 (if x <? 124064 then
 (if x <? 101108 then
 (if x <? 97356 then
 (if x <? 96020 then
 (if x <? 94652 then
 (if x <? 93972 then
 (if x =? 93672 then Some 893 else None) else
 (if x <? 94240 then
 (if x =? 93972 then Some 942 else None) else
 (if x =? 94240 then Some 103 else None))) else
 (if x <? 95208 then
 (if x =? 94652 then Some 1318 else None) else
 (if x <? 95628 then
 (if x =? 95208 then Some 88 else None) else
 (if x =? 95628 then Some 85 else None)))) else
 (if x <? 96452 then
 (if x <? 96060 then
 (if x =? 96020 then Some 6 else None) else
 (if x <? 96108 then
 (if x =? 96060 then Some 8 else None) else
 (if x =? 96108 then Some 82 else None))) else
 (if x <? 96624 then
 (if x =? 96452 then Some 40 else None) else
 (if x <? 96992 then
 (if x =? 96624 then Some 200 else None) else
 (if x =? 96992 then Some 83 else None))))) else
 (if x <? 99208 then
 (if x <? 97596 then
 (if x <? 97368 then
 (if x =? 97356 then Some 85 else None) else
 (if x <? 97592 then
 (if x =? 97368 then Some 84 else None) else
 (if x =? 97592 then Some 41 else None))) else
 (if x <? 97768 then
 (if x =? 97596 then Some 40 else None) else
 (if x <? 98488 then
 (if x =? 97768 then Some 808 else None) else
 (if x =? 98488 then Some 768 else None)))) else
 (if x <? 99888 then
 (if x <? 99352 then
 (if x =? 99208 then Some 24 else None) else
 (if x <? 99484 then
 (if x =? 99352 then Some 25 else None) else
 (if x =? 99484 then Some 174 else None))) else
 (if x <? 100460 then
 (if x <? 100224 then
 (if x =? 99888 then Some 164 else None) else
 (if x =? 100224 then Some 886 else None)) else
 (if x <? 100888 then
 (if x =? 100460 then Some 1025 else None) else
 (if x =? 100888 then Some 933 else None)))))) else
 (if x <? 108652 then
 (if x <? 104604 then
 (if x <? 104324 then
 (if x <? 102120 then
 (if x =? 101108 then Some 844 else None) else
 (if x <? 103672 then
 (if x =? 102120 then Some 2329 else None) else
 (if x =? 103672 then Some 227 else None))) else
 (if x <? 104588 then
 (if x =? 104324 then Some 277 else None) else
 (if x <? 104596 then
 (if x =? 104588 then Some 2 else None) else
 (if x =? 104596 then Some 2 else None)))) else
 (if x <? 106444 then
 (if x <? 104704 then
 (if x =? 104604 then Some 21 else None) else
 (if x <? 105220 then
 (if x =? 104704 then Some 311 else None) else
 (if x =? 105220 then Some 1099 else None))) else
 (if x <? 107676 then
 (if x <? 107668 then
 (if x =? 106444 then Some 1059 else None) else
 (if x =? 107668 then Some 2 else None)) else
 (if x <? 108132 then
 (if x =? 107676 then Some 197 else None) else
 (if x =? 108132 then Some 172 else None))))) else
 (if x <? 119488 then
 (if x <? 114652 then
 (if x <? 108908 then
 (if x =? 108652 then Some 86 else None) else
 (if x <? 109192 then
 (if x =? 108908 then Some 99 else None) else
 (if x =? 109192 then Some 1390 else None))) else
 (if x <? 118404 then
 (if x =? 114652 then Some 1064 else None) else
 (if x <? 119448 then
 (if x =? 118404 then Some 2676 else None) else
 (if x =? 119448 then Some 2686 else None)))) else
 (if x <? 123860 then
 (if x <? 122984 then
 (if x =? 119488 then Some 605 else None) else
 (if x <? 123264 then
 (if x =? 122984 then Some 80 else None) else
 (if x =? 123264 then Some 179 else None))) else
 (if x <? 123944 then
 (if x <? 123900 then
 (if x =? 123860 then Some 615 else None) else
 (if x =? 123900 then Some 2687 else None)) else
 (if x <? 124004 then
 (if x =? 123944 then Some 2041 else None) else
 (if x =? 124004 then Some 190 else None))))))) else
 (if x <? 177376 then
 (if x <? 152368 then
 (if x <? 125460 then
 (if x <? 125244 then
 (if x <? 125124 then
 (if x =? 124064 then Some 4308 else None) else
 (if x <? 125184 then
 (if x =? 125124 then Some 4323 else None) else
 (if x =? 125184 then Some 620 else None))) else
 (if x <? 125356 then
 (if x =? 125244 then Some 28 else None) else
 (if x <? 125436 then
 (if x =? 125356 then Some 20 else None) else
 (if x =? 125436 then Some 13 else None)))) else
 (if x <? 143500 then
 (if x <? 129580 then
 (if x =? 125460 then Some 11517 else None) else
 (if x <? 135800 then
 (if x =? 129580 then Some 17381 else None) else
 (if x =? 135800 then Some 23471 else None))) else
 (if x <? 144900 then
 (if x =? 143500 then Some 29298 else None) else
 (if x <? 151136 then
 (if x =? 144900 then Some 53726 else None) else
 (if x =? 151136 then Some 6128 else None))))) else
 (if x <? 170936 then
 (if x <? 159852 then
 (if x <? 153100 then
 (if x =? 152368 then Some 3874 else None) else
 (if x <? 154888 then
 (if x =? 153100 then Some 6911 else None) else
 (if x =? 154888 then Some 74058 else None))) else
 (if x <? 160492 then
 (if x =? 159852 then Some 1126 else None) else
 (if x <? 161340 then
 (if x =? 160492 then Some 75525 else None) else
 (if x =? 161340 then Some 2873 else None)))) else
 (if x <? 175256 then
 (if x <? 173336 then
 (if x =? 170936 then Some 8054 else None) else
 (if x <? 173808 then
 (if x =? 173336 then Some 7692 else None) else
 (if x =? 173808 then Some 8533 else None))) else
 (if x <? 176064 then
 (if x <? 175528 then
 (if x =? 175256 then Some 16282 else None) else
 (if x =? 175528 then Some 16750 else None)) else
 (if x <? 176916 then
 (if x =? 176064 then Some 16390 else None) else
 (if x =? 176916 then Some 344 else None)))))) else
 (if x <? 189000 then
 (if x <? 179736 then
 (if x <? 179124 then
 (if x <? 178192 then
 (if x =? 177376 then Some 8525 else None) else
 (if x <? 178840 then
 (if x =? 178192 then Some 16239 else None) else
 (if x =? 178840 then Some 145 else None))) else
 (if x <? 179136 then
 (if x =? 179124 then Some 3 else None) else
 (if x <? 179176 then
 (if x =? 179136 then Some 10 else None) else
 (if x =? 179176 then Some 159 else None)))) else
 (if x <? 183328 then
 (if x <? 182412 then
 (if x =? 179736 then Some 2329 else None) else
 (if x <? 182668 then
 (if x =? 182412 then Some 2655 else None) else
 (if x =? 182668 then Some 98 else None))) else
 (if x <? 185060 then
 (if x <? 184644 then
 (if x =? 183328 then Some 424 else None) else
 (if x =? 184644 then Some 183 else None)) else
 (if x <? 187360 then
 (if x =? 185060 then Some 1399 else None) else
 (if x =? 187360 then Some 1505 else None))))) else
 (if x <? 200004 then
 (if x <? 193872 then
 (if x <? 189488 then
 (if x =? 189000 then Some 513 else None) else
 (if x <? 192852 then
 (if x =? 189488 then Some 5786 else None) else
 (if x =? 192852 then Some 17407 else None))) else
 (if x <? 194140 then
 (if x =? 193872 then Some 15802 else None) else
 (if x <? 198844 then
 (if x =? 194140 then Some 101639 else None) else
 (if x =? 198844 then Some 25864 else None)))) else
 (if x <? 202820 then
 (if x <? 200896 then
 (if x =? 200004 then Some 25615 else None) else
 (if x <? 201792 then
 (if x =? 200896 then Some 33996 else None) else
 (if x =? 201792 then Some 25691 else None))) else
 (if x <? 205376 then
 (if x <? 203580 then
 (if x =? 202820 then Some 25442 else None) else
 (if x =? 203580 then Some 137075 else None)) else
 (if x <? 206612 then
 (if x =? 205376 then Some 702203 else None) else
 (if x =? 206612 then Some 828620 else None))))))))) else
 (if x <? 286436 then
 (if x <? 249928 then
 (if x <? 231788 then
 (if x <? 222404 then
 (if x <? 209188 then
 (if x <? 208508 then
 (if x <? 208000 then
 (if x =? 207640 then Some 202 else None) else
 (if x <? 208272 then
 (if x =? 208000 then Some 1265 else None) else
 (if x =? 208272 then Some 1308 else None))) else
 (if x <? 208784 then
 (if x =? 208508 then Some 1602 else None) else
 (if x <? 209000 then
 (if x =? 208784 then Some 1258 else None) else
 (if x =? 209000 then Some 1255 else None)))) else
 (if x <? 218012 then
 (if x <? 213616 then
 (if x =? 209188 then Some 38735 else None) else
 (if x <? 214332 then
 (if x =? 213616 then Some 730 else None) else
 (if x =? 214332 then Some 5915 else None))) else
 (if x <? 218508 then
 (if x =? 218012 then Some 6801 else None) else
 (if x <? 219576 then
 (if x =? 218508 then Some 39982 else None) else
 (if x =? 219576 then Some 4649 else None))))) else
 (if x <? 229220 then
 (if x <? 224116 then
 (if x <? 222564 then
 (if x =? 222404 then Some 4683 else None) else
 (if x <? 223872 then
 (if x =? 222564 then Some 6438 else None) else
 (if x =? 223872 then Some 166 else None))) else
 (if x <? 226892 then
 (if x =? 224116 then Some 3054 else None) else
 (if x <? 227204 then
 (if x =? 226892 then Some 267 else None) else
 (if x =? 227204 then Some 17842 else None)))) else
 (if x <? 230384 then
 (if x <? 229232 then
 (if x =? 229220 then Some 3 else None) else
 (if x <? 230160 then
 (if x =? 229232 then Some 2559 else None) else
 (if x =? 230160 then Some 38 else None))) else
 (if x <? 231088 then
 (if x <? 230964 then
 (if x =? 230384 then Some 322 else None) else
 (if x =? 230964 then Some 25 else None)) else
 (if x <? 231344 then
 (if x =? 231088 then Some 50 else None) else
 (if x =? 231344 then Some 349 else None)))))) else
 (if x <? 240188 then
 (if x <? 233628 then
 (if x <? 232820 then
 (if x <? 232432 then
 (if x =? 231788 then Some 4031 else None) else
 (if x <? 232616 then
 (if x =? 232432 then Some 209 else None) else
 (if x =? 232616 then Some 207 else None))) else
 (if x <? 233096 then
 (if x =? 232820 then Some 222 else None) else
 (if x <? 233352 then
 (if x =? 233096 then Some 218 else None) else
 (if x =? 233352 then Some 260 else None)))) else
 (if x <? 236964 then
 (if x <? 233672 then
 (if x =? 233628 then Some 11 else None) else
 (if x <? 234612 then
 (if x =? 233672 then Some 1773 else None) else
 (if x =? 234612 then Some 5879 else None))) else
 (if x <? 239328 then
 (if x =? 236964 then Some 5964 else None) else
 (if x <? 239620 then
 (if x =? 239328 then Some 5993 else None) else
 (if x =? 239620 then Some 6091 else None))))) else
 (if x <? 243236 then
 (if x <? 242172 then
 (if x <? 241064 then
 (if x =? 240188 then Some 6765 else None) else
 (if x <? 241960 then
 (if x =? 241064 then Some 180 else None) else
 (if x =? 241960 then Some 83 else None))) else
 (if x <? 242360 then
 (if x =? 242172 then Some 202 else None) else
 (if x <? 242528 then
 (if x =? 242360 then Some 6799 else None) else
 (if x =? 242528 then Some 1061 else None)))) else
 (if x <? 245272 then
 (if x <? 243816 then
 (if x =? 243236 then Some 1373 else None) else
 (if x <? 244524 then
 (if x =? 243816 then Some 836 else None) else
 (if x =? 244524 then Some 1094 else None))) else
 (if x <? 248560 then
 (if x <? 246252 then
 (if x =? 245272 then Some 887 else None) else
 (if x =? 246252 then Some 1461 else None)) else
 (if x <? 249460 then
 (if x =? 248560 then Some 646 else None) else
 (if x =? 249460 then Some 436 else None))))))) else
 (if x <? 269352 then
 (if x <? 259616 then
 (if x <? 256096 then
 (if x <? 253156 then
 (if x <? 252068 then
 (if x =? 249928 then Some 799 else None) else
 (if x <? 252648 then
 (if x =? 252068 then Some 899 else None) else
 (if x =? 252648 then Some 2600 else None))) else
 (if x <? 253888 then
 (if x =? 253156 then Some 510 else None) else
 (if x <? 256028 then
 (if x =? 253888 then Some 2054 else None) else
 (if x =? 256028 then Some 11 else None)))) else
 (if x <? 258164 then
 (if x <? 257808 then
 (if x =? 256096 then Some 2906 else None) else
 (if x <? 258136 then
 (if x =? 257808 then Some 2974 else None) else
 (if x =? 258136 then Some 90 else None))) else
 (if x <? 258404 then
 (if x =? 258164 then Some 47 else None) else
 (if x <? 258856 then
 (if x =? 258404 then Some 1027 else None) else
 (if x =? 258856 then Some 1174 else None))))) else
 (if x <? 266148 then
 (if x <? 261456 then
 (if x <? 260072 then
 (if x =? 259616 then Some 3999 else None) else
 (if x <? 260500 then
 (if x =? 260072 then Some 4106 else None) else
 (if x =? 260500 then Some 4436 else None))) else
 (if x <? 264484 then
 (if x =? 261456 then Some 8045 else None) else
 (if x <? 265876 then
 (if x =? 264484 then Some 1321 else None) else
 (if x =? 265876 then Some 1265 else None)))) else
 (if x <? 266772 then
 (if x <? 266328 then
 (if x =? 266148 then Some 1299 else None) else
 (if x <? 266584 then
 (if x =? 266328 then Some 1312 else None) else
 (if x =? 266584 then Some 1255 else None))) else
 (if x <? 267216 then
 (if x <? 266988 then
 (if x =? 266772 then Some 1258 else None) else
 (if x =? 266988 then Some 1259 else None)) else
 (if x <? 267404 then
 (if x =? 267216 then Some 1255 else None) else
 (if x =? 267404 then Some 9687 else None)))))) else
 (if x <? 276580 then
 (if x <? 276448 then
 (if x <? 276248 then
 (if x <? 270020 then
 (if x =? 269352 then Some 2917 else None) else
 (if x <? 271732 then
 (if x =? 270020 then Some 12151 else None) else
 (if x =? 271732 then Some 47671 else None))) else
 (if x <? 276416 then
 (if x =? 276248 then Some 47699 else None) else
 (if x <? 276424 then
 (if x =? 276416 then Some 2 else None) else
 (if x =? 276424 then Some 6 else None)))) else
 (if x <? 276496 then
 (if x <? 276456 then
 (if x =? 276448 then Some 2 else None) else
 (if x <? 276480 then
 (if x =? 276456 then Some 6 else None) else
 (if x =? 276480 then Some 4 else None))) else
 (if x <? 276544 then
 (if x <? 276520 then
 (if x =? 276496 then Some 6 else None) else
 (if x =? 276520 then Some 6 else None)) else
 (if x <? 276572 then
 (if x =? 276544 then Some 5 else None) else
 (if x =? 276572 then Some 2 else None))))) else
 (if x <? 279564 then
 (if x <? 277516 then
 (if x <? 276592 then
 (if x =? 276580 then Some 3 else None) else
 (if x <? 277308 then
 (if x =? 276592 then Some 730 else None) else
 (if x =? 277308 then Some 141 else None))) else
 (if x <? 277556 then
 (if x =? 277516 then Some 206 else None) else
 (if x <? 277996 then
 (if x =? 277556 then Some 169 else None) else
 (if x =? 277996 then Some 1157 else None)))) else
 (if x <? 281144 then
 (if x <? 280016 then
 (if x =? 279564 then Some 372 else None) else
 (if x <? 280748 then
 (if x =? 280016 then Some 660 else None) else
 (if x =? 280748 then Some 778 else None))) else
 (if x <? 283052 then
 (if x <? 282716 then
 (if x =? 281144 then Some 4489 else None) else
 (if x =? 282716 then Some 1019 else None)) else
 (if x <? 286424 then
 (if x =? 283052 then Some 14488 else None) else
 (if x =? 286424 then Some 14491 else None)))))))) else
 (if x <? 313052 then
 (if x <? 301488 then
 (if x <? 292624 then
 (if x <? 287192 then
 (if x <? 287144 then
 (if x <? 286592 then
 (if x =? 286436 then Some 801 else None) else
 (if x <? 287128 then
 (if x =? 286592 then Some 15380 else None) else
 (if x =? 287128 then Some 15384 else None))) else
 (if x <? 287160 then
 (if x =? 287144 then Some 15384 else None) else
 (if x <? 287176 then
 (if x =? 287160 then Some 15384 else None) else
 (if x =? 287176 then Some 15384 else None)))) else
 (if x <? 287968 then
 (if x <? 287208 then
 (if x =? 287192 then Some 15384 else None) else
 (if x <? 287224 then
 (if x =? 287208 then Some 15384 else None) else
 (if x =? 287224 then Some 241 else None))) else
 (if x <? 291256 then
 (if x =? 287968 then Some 61942 else None) else
 (if x <? 291984 then
 (if x =? 291256 then Some 136327 else None) else
 (if x =? 291984 then Some 1126 else None))))) else
 (if x <? 297620 then
 (if x <? 294128 then
 (if x <? 293376 then
 (if x =? 292624 then Some 138029 else None) else
 (if x <? 294060 then
 (if x =? 293376 then Some 137770 else None) else
 (if x =? 294060 then Some 10 else None))) else
 (if x <? 295112 then
 (if x =? 294128 then Some 265 else None) else
 (if x <? 295688 then
 (if x =? 295112 then Some 369 else None) else
 (if x =? 295688 then Some 14319 else None)))) else
 (if x <? 300496 then
 (if x <? 298900 then
 (if x =? 297620 then Some 6917 else None) else
 (if x <? 299684 then
 (if x =? 298900 then Some 2915 else None) else
 (if x =? 299684 then Some 816 else None))) else
 (if x <? 300892 then
 (if x <? 300516 then
 (if x =? 300496 then Some 5 else None) else
 (if x =? 300516 then Some 2378 else None)) else
 (if x <? 301208 then
 (if x =? 300892 then Some 163 else None) else
 (if x =? 301208 then Some 221 else None)))))) else
 (if x <? 307244 then
 (if x <? 303396 then
 (if x <? 302120 then
 (if x <? 301668 then
 (if x =? 301488 then Some 260 else None) else
 (if x <? 301952 then
 (if x =? 301668 then Some 270 else None) else
 (if x =? 301952 then Some 2365 else None))) else
 (if x <? 302796 then
 (if x =? 302120 then Some 1169 else None) else
 (if x <? 303220 then
 (if x =? 302796 then Some 9464 else None) else
 (if x =? 303220 then Some 9499 else None)))) else
 (if x <? 305660 then
 (if x <? 303880 then
 (if x =? 303396 then Some 9369 else None) else
 (if x <? 305292 then
 (if x =? 303880 then Some 21815 else None) else
 (if x =? 305292 then Some 352 else None))) else
 (if x <? 306524 then
 (if x <? 305952 then
 (if x =? 305660 then Some 9630 else None) else
 (if x =? 305952 then Some 14453 else None)) else
 (if x <? 306788 then
 (if x =? 306524 then Some 14768 else None) else
 (if x =? 306788 then Some 17052 else None))))) else
 (if x <? 310652 then
 (if x <? 308752 then
 (if x <? 307508 then
 (if x =? 307244 then Some 17367 else None) else
 (if x <? 308444 then
 (if x =? 307508 then Some 3455 else None) else
 (if x =? 308444 then Some 410 else None))) else
 (if x <? 309668 then
 (if x =? 308752 then Some 27677 else None) else
 (if x <? 310336 then
 (if x =? 309668 then Some 24886 else None) else
 (if x =? 310336 then Some 401 else None)))) else
 (if x <? 311936 then
 (if x <? 310816 then
 (if x =? 310652 then Some 17084 else None) else
 (if x <? 311456 then
 (if x =? 310816 then Some 12475 else None) else
 (if x =? 311456 then Some 30008 else None))) else
 (if x <? 312580 then
 (if x <? 312296 then
 (if x =? 311936 then Some 150 else None) else
 (if x =? 312296 then Some 17260 else None)) else
 (if x <? 312884 then
 (if x =? 312580 then Some 17262 else None) else
 (if x =? 312884 then Some 2951 else None))))))) else
 (if x <? 327976 then
 (if x <? 320936 then
 (if x <? 316216 then
 (if x <? 315124 then
 (if x <? 313960 then
 (if x =? 313052 then Some 24210 else None) else
 (if x <? 314864 then
 (if x =? 313960 then Some 2837 else None) else
 (if x =? 314864 then Some 5843 else None))) else
 (if x <? 315532 then
 (if x =? 315124 then Some 9028 else None) else
 (if x <? 316048 then
 (if x =? 315532 then Some 29614 else None) else
 (if x =? 316048 then Some 2365 else None)))) else
 (if x <? 319020 then
 (if x <? 316980 then
 (if x =? 316216 then Some 3377 else None) else
 (if x <? 318432 then
 (if x =? 316980 then Some 53690 else None) else
 (if x =? 318432 then Some 26816 else None))) else
 (if x <? 319456 then
 (if x =? 319020 then Some 26757 else None) else
 (if x <? 319836 then
 (if x =? 319456 then Some 26747 else None) else
 (if x =? 319836 then Some 30977 else None))))) else
 (if x <? 324092 then
 (if x <? 322960 then
 (if x <? 321340 then
 (if x =? 320936 then Some 2424 else None) else
 (if x <? 322876 then
 (if x =? 321340 then Some 18195 else None) else
 (if x =? 322876 then Some 15 else None))) else
 (if x <? 323300 then
 (if x =? 322960 then Some 398 else None) else
 (if x <? 323640 then
 (if x =? 323300 then Some 378 else None) else
 (if x =? 323640 then Some 305 else None)))) else
 (if x <? 326060 then
 (if x <? 324668 then
 (if x =? 324092 then Some 2716 else None) else
 (if x <? 325768 then
 (if x =? 324668 then Some 5713 else None) else
 (if x =? 325768 then Some 346 else None))) else
 (if x <? 327120 then
 (if x <? 326856 then
 (if x =? 326060 then Some 9118 else None) else
 (if x =? 326856 then Some 8098 else None)) else
 (if x <? 327504 then
 (if x =? 327120 then Some 6135 else None) else
 (if x =? 327504 then Some 6094 else None)))))) else
 (if x <? 341020 then
 (if x <? 332544 then
 (if x <? 328876 then
 (if x <? 328300 then
 (if x =? 327976 then Some 6126 else None) else
 (if x <? 328440 then
 (if x =? 328300 then Some 5742 else None) else
 (if x =? 328440 then Some 12094 else None))) else
 (if x <? 329344 then
 (if x =? 328876 then Some 24684 else None) else
 (if x <? 330944 then
 (if x =? 329344 then Some 15488 else None) else
 (if x =? 330944 then Some 28025 else None)))) else
 (if x <? 333936 then
 (if x <? 332952 then
 (if x =? 332544 then Some 115 else None) else
 (if x <? 333300 then
 (if x =? 332952 then Some 360 else None) else
 (if x =? 333300 then Some 819 else None))) else
 (if x <? 337672 then
 (if x <? 337432 then
 (if x =? 333936 then Some 37698 else None) else
 (if x =? 337432 then Some 55944 else None)) else
 (if x <? 337808 then
 (if x =? 337672 then Some 18 else None) else
 (if x =? 337808 then Some 491 else None))))) else
 (if x <? 356912 then
 (if x <? 355768 then
 (if x <? 341312 then
 (if x =? 341020 then Some 863 else None) else
 (if x <? 352796 then
 (if x =? 341312 then Some 5473 else None) else
 (if x =? 352796 then Some 8187 else None))) else
 (if x <? 356852 then
 (if x =? 355768 then Some 367 else None) else
 (if x <? 356888 then
 (if x =? 356852 then Some 7 else None) else
 (if x =? 356888 then Some 4 else None)))) else
 (if x <? 357688 then
 (if x <? 357092 then
 (if x =? 356912 then Some 41 else None) else
 (if x <? 357236 then
 (if x =? 357092 then Some 71 else None) else
 (if x =? 357236 then Some 280 else None))) else
 (if x <? 357968 then
 (if x <? 357836 then
 (if x =? 357688 then Some 312 else None) else
 (if x =? 357836 then Some 26 else None)) else
 (if x <? 358016 then
 (if x =? 357968 then Some 10 else None) else
 (if x =? 358016 then Some 17 else None)))))))))) else
 (if x <? 603560 then
 (if x <? 429128 then
 (if x <? 386132 then
 (if x <? 367264 then
 (if x <? 362808 then
 (if x <? 359464 then
 (if x <? 358716 then
 (if x <? 358428 then
 (if x =? 358100 then Some 67 else None) else
 (if x <? 358688 then
 (if x =? 358428 then Some 60 else None) else
 (if x =? 358688 then Some 7 else None))) else
 (if x <? 358796 then
 (if x =? 358716 then Some 20 else None) else
 (if x <? 358892 then
 (if x =? 358796 then Some 20 else None) else
 (if x =? 358892 then Some 316 else None)))) else
 (if x <? 360332 then
 (if x <? 359616 then
 (if x =? 359464 then Some 348 else None) else
 (if x <? 359912 then
 (if x =? 359616 then Some 352 else None) else
 (if x =? 359912 then Some 224 else None))) else
 (if x <? 361628 then
 (if x =? 360332 then Some 812 else None) else
 (if x <? 362140 then
 (if x =? 361628 then Some 1725 else None) else
 (if x =? 362140 then Some 365 else None))))) else
 (if x <? 365004 then
 (if x <? 364372 then
 (if x <? 363328 then
 (if x =? 362808 then Some 1311 else None) else
 (if x <? 363664 then
 (if x =? 363328 then Some 153 else None) else
 (if x =? 363664 then Some 328 else None))) else
 (if x <? 364468 then
 (if x =? 364372 then Some 20 else None) else
 (if x <? 364736 then
 (if x =? 364468 then Some 258 else None) else
 (if x =? 364736 then Some 248 else None)))) else
 (if x <? 366704 then
 (if x <? 366644 then
 (if x =? 365004 then Some 2347 else None) else
 (if x <? 366680 then
 (if x =? 366644 then Some 9 else None) else
 (if x =? 366680 then Some 6 else None))) else
 (if x <? 366928 then
 (if x <? 366760 then
 (if x =? 366704 then Some 12 else None) else
 (if x =? 366760 then Some 200 else None)) else
 (if x <? 367096 then
 (if x =? 366928 then Some 2365 else None) else
 (if x =? 367096 then Some 233 else None)))))) else
 (if x <? 376404 then
 (if x <? 371240 then
 (if x <? 368948 then
 (if x <? 367420 then
 (if x =? 367264 then Some 2397 else None) else
 (if x <? 368184 then
 (if x =? 367420 then Some 571 else None) else
 (if x =? 368184 then Some 1221 else None))) else
 (if x <? 369712 then
 (if x =? 368948 then Some 575 else None) else
 (if x <? 370476 then
 (if x =? 369712 then Some 1442 else None) else
 (if x =? 370476 then Some 1681 else None)))) else
 (if x <? 373684 then
 (if x <? 372004 then
 (if x =? 371240 then Some 1444 else None) else
 (if x <? 372768 then
 (if x =? 372004 then Some 1682 else None) else
 (if x =? 372768 then Some 770 else None))) else
 (if x <? 374600 then
 (if x =? 373684 then Some 2621 else None) else
 (if x <? 375484 then
 (if x =? 374600 then Some 2387 else None) else
 (if x =? 375484 then Some 830 else None))))) else
 (if x <? 380836 then
 (if x <? 378696 then
 (if x <? 377168 then
 (if x =? 376404 then Some 587 else None) else
 (if x <? 377932 then
 (if x =? 377168 then Some 600 else None) else
 (if x =? 377932 then Some 587 else None))) else
 (if x <? 379460 then
 (if x =? 378696 then Some 600 else None) else
 (if x <? 380224 then
 (if x =? 379460 then Some 591 else None) else
 (if x =? 380224 then Some 536 else None)))) else
 (if x <? 382840 then
 (if x <? 381504 then
 (if x =? 380836 then Some 523 else None) else
 (if x <? 382172 then
 (if x =? 381504 then Some 523 else None) else
 (if x =? 382172 then Some 523 else None))) else
 (if x <? 384292 then
 (if x <? 383356 then
 (if x =? 382840 then Some 472 else None) else
 (if x =? 383356 then Some 670 else None)) else
 (if x <? 385212 then
 (if x =? 384292 then Some 633 else None) else
 (if x =? 385212 then Some 633 else None))))))) else
 (if x <? 402472 then
 (if x <? 394752 then
 (if x <? 391360 then
 (if x <? 389804 then
 (if x <? 387052 then
 (if x =? 386132 then Some 806 else None) else
 (if x <? 387668 then
 (if x =? 387052 then Some 598 else None) else
 (if x =? 387668 then Some 3321 else None))) else
 (if x <? 389976 then
 (if x =? 389804 then Some 46 else None) else
 (if x <? 390436 then
 (if x =? 389976 then Some 151 else None) else
 (if x =? 390436 then Some 243 else None)))) else
 (if x <? 392344 then
 (if x <? 391728 then
 (if x =? 391360 then Some 454 else None) else
 (if x <? 392096 then
 (if x =? 391728 then Some 454 else None) else
 (if x =? 392096 then Some 79 else None))) else
 (if x <? 393256 then
 (if x =? 392344 then Some 2021 else None) else
 (if x <? 393976 then
 (if x =? 393256 then Some 1520 else None) else
 (if x =? 393976 then Some 2113 else None))))) else
 (if x <? 399772 then
 (if x <? 398028 then
 (if x <? 395120 then
 (if x =? 394752 then Some 454 else None) else
 (if x <? 397680 then
 (if x =? 395120 then Some 3062 else None) else
 (if x =? 397680 then Some 121 else None))) else
 (if x <? 399204 then
 (if x =? 398028 then Some 1177 else None) else
 (if x <? 399648 then
 (if x =? 399204 then Some 436 else None) else
 (if x =? 399648 then Some 31 else None)))) else
 (if x <? 400320 then
 (if x <? 400180 then
 (if x =? 399772 then Some 142 else None) else
 (if x <? 400240 then
 (if x =? 400180 then Some 13 else None) else
 (if x =? 400240 then Some 15 else None))) else
 (if x <? 401564 then
 (if x <? 400956 then
 (if x =? 400320 then Some 507 else None) else
 (if x =? 400956 then Some 215 else None)) else
 (if x <? 402300 then
 (if x =? 401564 then Some 225 else None) else
 (if x =? 402300 then Some 341 else None)))))) else
 (if x <? 417484 then
 (if x <? 412500 then
 (if x <? 406512 then
 (if x <? 405976 then
 (if x =? 402472 then Some 3023 else None) else
 (if x <? 406244 then
 (if x =? 405976 then Some 385 else None) else
 (if x =? 406244 then Some 2550 else None))) else
 (if x <? 407624 then
 (if x =? 406512 then Some 31655 else None) else
 (if x <? 411736 then
 (if x =? 407624 then Some 81288 else None) else
 (if x =? 411736 then Some 1393 else None)))) else
 (if x <? 414852 then
 (if x <? 413440 then
 (if x =? 412500 then Some 4118 else None) else
 (if x <? 413920 then
 (if x =? 413440 then Some 759 else None) else
 (if x =? 413920 then Some 20842 else None))) else
 (if x <? 415816 then
 (if x <? 415336 then
 (if x =? 414852 then Some 760 else None) else
 (if x =? 415336 then Some 759 else None)) else
 (if x <? 416200 then
 (if x =? 415816 then Some 426 else None) else
 (if x =? 416200 then Some 1252 else None))))) else
 (if x <? 421016 then
 (if x <? 420092 then
 (if x <? 417856 then
 (if x =? 417484 then Some 455 else None) else
 (if x <? 419920 then
 (if x =? 417856 then Some 1923 else None) else
 (if x =? 419920 then Some 1960 else None))) else
 (if x <? 420460 then
 (if x =? 420092 then Some 454 else None) else
 (if x <? 420628 then
 (if x =? 420460 then Some 1959 else None) else
 (if x =? 420628 then Some 427 else None)))) else
 (if x <? 424876 then
 (if x <? 421280 then
 (if x =? 421016 then Some 20878 else None) else
 (if x <? 422196 then
 (if x =? 421280 then Some 24381 else None) else
 (if x =? 422196 then Some 25862 else None))) else
 (if x <? 427356 then
 (if x <? 425244 then
 (if x =? 424876 then Some 454 else None) else
 (if x =? 425244 then Some 1838 else None)) else
 (if x <? 428636 then
 (if x =? 427356 then Some 21324 else None) else
 (if x =? 428636 then Some 17817 else None)))))))) else
 (if x <? 511292 then
 (if x <? 469364 then
 (if x <? 435888 then
 (if x <? 433040 then
 (if x <? 430532 then
 (if x <? 429156 then
 (if x =? 429128 then Some 7 else None) else
 (if x <? 429624 then
 (if x =? 429156 then Some 451 else None) else
 (if x =? 429624 then Some 820 else None))) else
 (if x <? 431096 then
 (if x =? 430532 then Some 5155 else None) else
 (if x <? 432476 then
 (if x =? 431096 then Some 910 else None) else
 (if x =? 432476 then Some 784 else None)))) else
 (if x <? 434408 then
 (if x <? 433496 then
 (if x =? 433040 then Some 480 else None) else
 (if x <? 433952 then
 (if x =? 433496 then Some 480 else None) else
 (if x =? 433952 then Some 480 else None))) else
 (if x <? 434864 then
 (if x =? 434408 then Some 480 else None) else
 (if x <? 435432 then
 (if x =? 434864 then Some 754 else None) else
 (if x =? 435432 then Some 480 else None))))) else
 (if x <? 444676 then
 (if x <? 440844 then
 (if x <? 437912 then
 (if x =? 435888 then Some 2450 else None) else
 (if x <? 439604 then
 (if x =? 437912 then Some 1872 else None) else
 (if x =? 439604 then Some 1496 else None))) else
 (if x <? 442064 then
 (if x =? 440844 then Some 1492 else None) else
 (if x <? 444496 then
 (if x =? 442064 then Some 113628 else None) else
 (if x =? 444496 then Some 61 else None)))) else
 (if x <? 449304 then
 (if x <? 448084 then
 (if x =? 444676 then Some 78164 else None) else
 (if x <? 448808 then
 (if x =? 448084 then Some 21464 else None) else
 (if x =? 448808 then Some 20945 else None))) else
 (if x <? 456424 then
 (if x <? 454216 then
 (if x =? 449304 then Some 207184 else None) else
 (if x =? 454216 then Some 62646 else None)) else
 (if x <? 468856 then
 (if x =? 456424 then Some 26110089 else None) else
 (if x =? 468856 then Some 2648 else None)))))) else
 (if x <? 482512 then
 (if x <? 476460 then
 (if x <? 471072 then
 (if x <? 469740 then
 (if x =? 469364 then Some 114 else None) else
 (if x <? 470748 then
 (if x =? 469740 then Some 25958973 else None) else
 (if x =? 470748 then Some 25959015 else None))) else
 (if x <? 471256 then
 (if x =? 471072 then Some 2417 else None) else
 (if x <? 475560 then
 (if x =? 471256 then Some 35302 else None) else
 (if x =? 475560 then Some 26147923 else None)))) else
 (if x <? 478316 then
 (if x <? 477760 then
 (if x =? 476460 then Some 25993876 else None) else
 (if x <? 477832 then
 (if x =? 477760 then Some 18 else None) else
 (if x =? 477832 then Some 269943 else None))) else
 (if x <? 481004 then
 (if x <? 480112 then
 (if x =? 478316 then Some 52379721 else None) else
 (if x =? 480112 then Some 31527 else None)) else
 (if x <? 482420 then
 (if x =? 481004 then Some 52443385 else None) else
 (if x =? 482420 then Some 23 else None))))) else
 (if x <? 487244 then
 (if x <? 484120 then
 (if x <? 483232 then
 (if x =? 482512 then Some 2554 else None) else
 (if x <? 483512 then
 (if x =? 483232 then Some 614 else None) else
 (if x =? 483512 then Some 375 else None))) else
 (if x <? 484600 then
 (if x =? 484120 then Some 298 else None) else
 (if x <? 485976 then
 (if x =? 484600 then Some 1854 else None) else
 (if x =? 485976 then Some 2280 else None)))) else
 (if x <? 495212 then
 (if x <? 489904 then
 (if x =? 487244 then Some 26088815 else None) else
 (if x <? 492172 then
 (if x =? 489904 then Some 26110036 else None) else
 (if x =? 492172 then Some 26093873 else None))) else
 (if x <? 497324 then
 (if x <? 496628 then
 (if x =? 495212 then Some 25994773 else None) else
 (if x =? 496628 then Some 152 else None)) else
 (if x <? 504480 then
 (if x =? 497324 then Some 26080759 else None) else
 (if x =? 504480 then Some 26063408 else None))))))) else
 (if x <? 554392 then
 (if x <? 531736 then
 (if x <? 524420 then
 (if x <? 522712 then
 (if x <? 516472 then
 (if x =? 511292 then Some 26045764 else None) else
 (if x <? 521612 then
 (if x =? 516472 then Some 26045759 else None) else
 (if x =? 521612 then Some 52473800 else None))) else
 (if x <? 524032 then
 (if x =? 522712 then Some 964 else None) else
 (if x <? 524296 then
 (if x =? 524032 then Some 31 else None) else
 (if x =? 524296 then Some 16 else None)))) else
 (if x <? 528028 then
 (if x <? 524512 then
 (if x =? 524420 then Some 12 else None) else
 (if x <? 526516 then
 (if x =? 524512 then Some 434 else None) else
 (if x =? 526516 then Some 1324 else None))) else
 (if x <? 529140 then
 (if x =? 528028 then Some 752 else None) else
 (if x <? 529316 then
 (if x =? 529140 then Some 44 else None) else
 (if x =? 529316 then Some 951 else None))))) else
 (if x <? 535764 then
 (if x <? 532184 then
 (if x <? 531868 then
 (if x =? 531736 then Some 22 else None) else
 (if x <? 531964 then
 (if x =? 531868 then Some 19 else None) else
 (if x =? 531964 then Some 37 else None))) else
 (if x <? 534860 then
 (if x =? 532184 then Some 351 else None) else
 (if x <? 535504 then
 (if x =? 534860 then Some 432 else None) else
 (if x =? 535504 then Some 79 else None)))) else
 (if x <? 541580 then
 (if x <? 540504 then
 (if x =? 535764 then Some 3639 else None) else
 (if x <? 541028 then
 (if x =? 540504 then Some 214 else None) else
 (if x =? 541028 then Some 180 else None))) else
 (if x <? 548956 then
 (if x <? 541908 then
 (if x =? 541580 then Some 110 else None) else
 (if x =? 541908 then Some 1628 else None)) else
 (if x <? 554332 then
 (if x =? 548956 then Some 1208 else None) else
 (if x =? 554332 then Some 620 else None)))))) else
 (if x <? 584776 then
 (if x <? 570936 then
 (if x <? 560384 then
 (if x <? 554504 then
 (if x =? 554392 then Some 28 else None) else
 (if x <? 554584 then
 (if x =? 554504 then Some 20 else None) else
 (if x =? 554584 then Some 15240 else None))) else
 (if x <? 566704 then
 (if x =? 560384 then Some 21988 else None) else
 (if x <? 569676 then
 (if x =? 566704 then Some 60014 else None) else
 (if x =? 569676 then Some 6998 else None)))) else
 (if x <? 580068 then
 (if x <? 572364 then
 (if x =? 570936 then Some 5166 else None) else
 (if x <? 578596 then
 (if x =? 572364 then Some 76114 else None) else
 (if x =? 578596 then Some 77933 else None))) else
 (if x <? 583864 then
 (if x <? 583344 then
 (if x =? 580068 then Some 1133 else None) else
 (if x =? 583344 then Some 182 else None)) else
 (if x <? 584456 then
 (if x =? 583864 then Some 190 else None) else
 (if x =? 584456 then Some 102 else None))))) else
 (if x <? 597784 then
 (if x <? 594980 then
 (if x <? 594860 then
 (if x =? 584776 then Some 2549 else None) else
 (if x <? 594960 then
 (if x =? 594860 then Some 2574 else None) else
 (if x =? 594960 then Some 2554 else None))) else
 (if x <? 595332 then
 (if x =? 594980 then Some 686 else None) else
 (if x <? 596092 then
 (if x =? 595332 then Some 541 else None) else
 (if x =? 596092 then Some 10891 else None)))) else
 (if x <? 602020 then
 (if x <? 598696 then
 (if x =? 597784 then Some 1642 else None) else
 (if x <? 600100 then
 (if x =? 598696 then Some 3089 else None) else
 (if x =? 600100 then Some 3313 else None))) else
 (if x <? 602848 then
 (if x <? 602544 then
 (if x =? 602020 then Some 10934 else None) else
 (if x =? 602544 then Some 10970 else None)) else
 (if x <? 603204 then
 (if x =? 602848 then Some 252 else None) else
 (if x =? 603204 then Some 260 else None))))))))) else
 (if x <? 789256 then
 (if x <? 729952 then
 (if x <? 657180 then
 (if x <? 626276 then
 (if x <? 604656 then
 (if x <? 604200 then
 (if x <? 603860 then
 (if x =? 603560 then Some 159 else None) else
 (if x <? 604184 then
 (if x =? 603860 then Some 603 else None) else
 (if x =? 604184 then Some 13 else None))) else
 (if x <? 604220 then
 (if x =? 604200 then Some 75 else None) else
 (if x <? 604376 then
 (if x =? 604220 then Some 71 else None) else
 (if x =? 604376 then Some 101 else None)))) else
 (if x <? 610128 then
 (if x <? 605104 then
 (if x =? 604656 then Some 367 else None) else
 (if x <? 605120 then
 (if x =? 605104 then Some 17 else None) else
 (if x =? 605120 then Some 127127 else None))) else
 (if x <? 617988 then
 (if x =? 610128 then Some 172214 else None) else
 (if x <? 620044 then
 (if x =? 617988 then Some 300553 else None) else
 (if x =? 620044 then Some 157331 else None))))) else
 (if x <? 637112 then
 (if x <? 630320 then
 (if x <? 627128 then
 (if x =? 626276 then Some 936 else None) else
 (if x <? 627408 then
 (if x =? 627128 then Some 100 else None) else
 (if x =? 627408 then Some 12678 else None))) else
 (if x <? 630588 then
 (if x =? 630320 then Some 56 else None) else
 (if x <? 631196 then
 (if x =? 630588 then Some 2861 else None) else
 (if x =? 631196 then Some 8222 else None)))) else
 (if x <? 646196 then
 (if x <? 637796 then
 (if x =? 637112 then Some 6631 else None) else
 (if x <? 644044 then
 (if x =? 637796 then Some 970977 else None) else
 (if x =? 644044 then Some 992212 else None))) else
 (if x <? 654268 then
 (if x <? 649132 then
 (if x =? 646196 then Some 14161 else None) else
 (if x =? 649132 then Some 45981 else None)) else
 (if x <? 655844 then
 (if x =? 654268 then Some 12128 else None) else
 (if x =? 655844 then Some 213230 else None)))))) else
 (if x <? 704052 then
 (if x <? 702456 then
 (if x <? 665060 then
 (if x <? 658264 then
 (if x =? 657180 then Some 327501 else None) else
 (if x <? 664084 then
 (if x =? 658264 then Some 1643535 else None) else
 (if x =? 664084 then Some 213948 else None))) else
 (if x <? 666040 then
 (if x =? 665060 then Some 328220 else None) else
 (if x <? 666848 then
 (if x =? 666040 then Some 1644016 else None) else
 (if x =? 666848 then Some 9056 else None)))) else
 (if x <? 702712 then
 (if x <? 702500 then
 (if x =? 702456 then Some 9 else None) else
 (if x <? 702568 then
 (if x =? 702500 then Some 15 else None) else
 (if x =? 702568 then Some 9 else None))) else
 (if x <? 703056 then
 (if x <? 702872 then
 (if x =? 702712 then Some 40 else None) else
 (if x =? 702872 then Some 46 else None)) else
 (if x <? 703572 then
 (if x =? 703056 then Some 197 else None) else
 (if x =? 703572 then Some 193 else None))))) else
 (if x <? 722928 then
 (if x <? 722724 then
 (if x <? 704576 then
 (if x =? 704052 then Some 162 else None) else
 (if x <? 704604 then
 (if x =? 704576 then Some 204 else None) else
 (if x =? 704604 then Some 8381 else None))) else
 (if x <? 722752 then
 (if x =? 722724 then Some 8388 else None) else
 (if x <? 722900 then
 (if x =? 722752 then Some 8418 else None) else
 (if x =? 722900 then Some 8388 else None)))) else
 (if x <? 728024 then
 (if x <? 722996 then
 (if x =? 722928 then Some 17 else None) else
 (if x <? 723376 then
 (if x =? 722996 then Some 146 else None) else
 (if x =? 723376 then Some 768 else None))) else
 (if x <? 729384 then
 (if x <? 728328 then
 (if x =? 728024 then Some 837 else None) else
 (if x =? 728328 then Some 16965 else None)) else
 (if x <? 729532 then
 (if x =? 729384 then Some 8419 else None) else
 (if x =? 729532 then Some 8493 else None))))))) else
 (if x <? 747120 then
 (if x <? 736028 then
 (if x <? 733464 then
 (if x <? 732664 then
 (if x <? 730936 then
 (if x =? 729952 then Some 244 else None) else
 (if x <? 731828 then
 (if x =? 730936 then Some 704 else None) else
 (if x =? 731828 then Some 8856 else None))) else
 (if x <? 733168 then
 (if x =? 732664 then Some 9236 else None) else
 (if x <? 733316 then
 (if x =? 733168 then Some 78 else None) else
 (if x =? 733316 then Some 69 else None)))) else
 (if x <? 734100 then
 (if x <? 733692 then
 (if x =? 733464 then Some 57 else None) else
 (if x <? 733808 then
 (if x =? 733692 then Some 27 else None) else
 (if x =? 733808 then Some 92 else None))) else
 (if x <? 734792 then
 (if x =? 734100 then Some 539 else None) else
 (if x <? 735484 then
 (if x =? 734792 then Some 531 else None) else
 (if x =? 735484 then Some 438 else None))))) else
 (if x <? 742164 then
 (if x <? 739424 then
 (if x <? 736036 then
 (if x =? 736028 then Some 541 else None) else
 (if x <? 736376 then
 (if x =? 736036 then Some 234 else None) else
 (if x =? 736376 then Some 26662 else None))) else
 (if x <? 740876 then
 (if x =? 739424 then Some 17629 else None) else
 (if x <? 741508 then
 (if x =? 740876 then Some 518 else None) else
 (if x =? 741508 then Some 16896 else None)))) else
 (if x <? 745992 then
 (if x <? 743904 then
 (if x =? 742164 then Some 35072 else None) else
 (if x <? 745532 then
 (if x =? 743904 then Some 45016 else None) else
 (if x =? 745532 then Some 8518 else None))) else
 (if x <? 746288 then
 (if x <? 746140 then
 (if x =? 745992 then Some 78 else None) else
 (if x =? 746140 then Some 69 else None)) else
 (if x <? 746672 then
 (if x =? 746288 then Some 277 else None) else
 (if x =? 746672 then Some 1711 else None)))))) else
 (if x <? 761380 then
 (if x <? 755300 then
 (if x <? 750844 then
 (if x <? 747568 then
 (if x =? 747120 then Some 1687 else None) else
 (if x <? 747984 then
 (if x =? 747568 then Some 1402 else None) else
 (if x =? 747984 then Some 245005 else None))) else
 (if x <? 751780 then
 (if x =? 750844 then Some 1125 else None) else
 (if x <? 755152 then
 (if x =? 751780 then Some 333022 else None) else
 (if x =? 755152 then Some 78 else None)))) else
 (if x <? 758016 then
 (if x <? 755564 then
 (if x =? 755300 then Some 402 else None) else
 (if x <? 756220 then
 (if x =? 755564 then Some 787 else None) else
 (if x =? 756220 then Some 745190 else None))) else
 (if x <? 758304 then
 (if x <? 758024 then
 (if x =? 758016 then Some 745192 else None) else
 (if x =? 758024 then Some 1539 else None)) else
 (if x <? 759836 then
 (if x =? 758304 then Some 1317752 else None) else
 (if x =? 759836 then Some 135049 else None))))) else
 (if x <? 767556 then
 (if x <? 766976 then
 (if x <? 762892 then
 (if x =? 761380 then Some 1491434 else None) else
 (if x <? 763156 then
 (if x =? 762892 then Some 1493029 else None) else
 (if x =? 763156 then Some 16917174 else None))) else
 (if x <? 767376 then
 (if x =? 766976 then Some 100 else None) else
 (if x <? 767408 then
 (if x =? 767376 then Some 17 else None) else
 (if x =? 767408 then Some 78 else None)))) else
 (if x <? 784500 then
 (if x <? 767916 then
 (if x =? 767556 then Some 243 else None) else
 (if x <? 774572 then
 (if x =? 767916 then Some 96418 else None) else
 (if x =? 774572 then Some 130570 else None))) else
 (if x <? 787192 then
 (if x <? 786108 then
 (if x =? 784500 then Some 227752 else None) else
 (if x =? 786108 then Some 17826 else None)) else
 (if x <? 788092 then
 (if x =? 787192 then Some 25549 else None) else
 (if x =? 788092 then Some 17957 else None)))))))) else
 (if x <? 894844 then
 (if x <? 849808 then
 (if x <? 807124 then
 (if x <? 791672 then
 (if x <? 791084 then
 (if x <? 790040 then
 (if x =? 789256 then Some 36640 else None) else
 (if x <? 790700 then
 (if x =? 790040 then Some 228087 else None) else
 (if x =? 790700 then Some 265 else None))) else
 (if x <? 791092 then
 (if x =? 791084 then Some 29 else None) else
 (if x <? 791240 then
 (if x =? 791092 then Some 78 else None) else
 (if x =? 791240 then Some 683 else None)))) else
 (if x <? 803436 then
 (if x <? 796456 then
 (if x =? 791672 then Some 266594 else None) else
 (if x <? 802160 then
 (if x =? 796456 then Some 374051 else None) else
 (if x =? 802160 then Some 641269 else None))) else
 (if x <? 804640 then
 (if x =? 803436 then Some 88801 else None) else
 (if x <? 805832 then
 (if x =? 804640 then Some 63144 else None) else
 (if x =? 805832 then Some 35779 else None))))) else
 (if x <? 825700 then
 (if x <? 814500 then
 (if x <? 808180 then
 (if x =? 807124 then Some 126145 else None) else
 (if x <? 808840 then
 (if x =? 808180 then Some 641616 else None) else
 (if x =? 808840 then Some 235732 else None))) else
 (if x <? 821540 then
 (if x =? 814500 then Some 342570 else None) else
 (if x <? 822888 then
 (if x =? 821540 then Some 779540 else None) else
 (if x =? 822888 then Some 2884011 else None)))) else
 (if x <? 839472 then
 (if x <? 827320 then
 (if x =? 825700 then Some 3736709 else None) else
 (if x <? 829280 then
 (if x =? 827320 then Some 67841 else None) else
 (if x =? 829280 then Some 238444 else None))) else
 (if x <? 845700 then
 (if x <? 840884 then
 (if x =? 839472 then Some 17258 else None) else
 (if x =? 840884 then Some 120305 else None)) else
 (if x <? 846584 then
 (if x =? 845700 then Some 586860 else None) else
 (if x =? 846584 then Some 224116 else None)))))) else
 (if x <? 878164 then
 (if x <? 866132 then
 (if x <? 861184 then
 (if x <? 857148 then
 (if x =? 849808 then Some 734487 else None) else
 (if x <? 858696 then
 (if x =? 857148 then Some 54532 else None) else
 (if x =? 858696 then Some 396752 else None))) else
 (if x <? 861960 then
 (if x =? 861184 then Some 1772851 else None) else
 (if x <? 865484 then
 (if x =? 861960 then Some 60529 else None) else
 (if x =? 865484 then Some 60659 else None)))) else
 (if x <? 871140 then
 (if x <? 866760 then
 (if x =? 866132 then Some 440 else None) else
 (if x <? 870996 then
 (if x =? 866760 then Some 25769555 else None) else
 (if x =? 870996 then Some 9086 else None))) else
 (if x <? 874652 then
 (if x <? 872412 then
 (if x =? 871140 then Some 203696 else None) else
 (if x =? 872412 then Some 605451 else None)) else
 (if x <? 875924 then
 (if x =? 874652 then Some 572326 else None) else
 (if x =? 875924 then Some 1693800 else None))))) else
 (if x <? 890704 then
 (if x <? 883140 then
 (if x <? 880788 then
 (if x =? 878164 then Some 16919161 else None) else
 (if x <? 881848 then
 (if x =? 880788 then Some 632894 else None) else
 (if x =? 881848 then Some 1917287 else None))) else
 (if x <? 886240 then
 (if x =? 883140 then Some 25902724 else None) else
 (if x <? 890648 then
 (if x =? 886240 then Some 10339 else None) else
 (if x =? 890648 then Some 12 else None)))) else
 (if x <? 892204 then
 (if x <? 890764 then
 (if x =? 890704 then Some 13 else None) else
 (if x <? 891272 then
 (if x =? 890764 then Some 203981 else None) else
 (if x =? 891272 then Some 606023 else None))) else
 (if x <? 893644 then
 (if x <? 892712 then
 (if x =? 892204 then Some 572611 else None) else
 (if x =? 892712 then Some 1694373 else None)) else
 (if x <? 894332 then
 (if x =? 893644 then Some 16919575 else None) else
 (if x =? 894332 then Some 633180 else None))))))) else
 (if x <? 930508 then
 (if x <? 909484 then
 (if x <? 899472 then
 (if x <? 896196 then
 (if x <? 895356 then
 (if x =? 894844 then Some 1917573 else None) else
 (if x <? 895868 then
 (if x =? 895356 then Some 25903010 else None) else
 (if x =? 895868 then Some 65 else None))) else
 (if x <? 896552 then
 (if x =? 896196 then Some 166 else None) else
 (if x <? 897140 then
 (if x =? 896552 then Some 10049 else None) else
 (if x =? 897140 then Some 77498 else None)))) else
 (if x <? 902768 then
 (if x <? 900188 then
 (if x =? 899472 then Some 1770 else None) else
 (if x <? 902292 then
 (if x =? 900188 then Some 1881 else None) else
 (if x =? 902292 then Some 172 else None))) else
 (if x <? 906272 then
 (if x =? 902768 then Some 7097 else None) else
 (if x <? 908820 then
 (if x =? 906272 then Some 25903063 else None) else
 (if x =? 908820 then Some 1065 else None))))) else
 (if x <? 914296 then
 (if x <? 910792 then
 (if x <? 910248 then
 (if x =? 909484 then Some 2307 else None) else
 (if x <? 910700 then
 (if x =? 910248 then Some 268 else None) else
 (if x =? 910700 then Some 19 else None))) else
 (if x <? 912180 then
 (if x =? 910792 then Some 1114 else None) else
 (if x <? 913376 then
 (if x =? 912180 then Some 4566 else None) else
 (if x =? 913376 then Some 369 else None)))) else
 (if x <? 917144 then
 (if x <? 915516 then
 (if x =? 914296 then Some 1152 else None) else
 (if x <? 916292 then
 (if x =? 915516 then Some 524 else None) else
 (if x =? 916292 then Some 9971 else None))) else
 (if x <? 921948 then
 (if x <? 921632 then
 (if x =? 917144 then Some 2024 else None) else
 (if x =? 921632 then Some 9725 else None)) else
 (if x <? 930100 then
 (if x =? 921948 then Some 27850 else None) else
 (if x =? 930100 then Some 272 else None)))))) else
 (if x <? 964000 then
 (if x <? 939856 then
 (if x <? 939580 then
 (if x <? 933912 then
 (if x =? 930508 then Some 4723 else None) else
 (if x <? 935620 then
 (if x =? 933912 then Some 6545 else None) else
 (if x =? 935620 then Some 29759 else None))) else
 (if x <? 939608 then
 (if x =? 939580 then Some 5 else None) else
 (if x <? 939636 then
 (if x =? 939608 then Some 5 else None) else
 (if x =? 939636 then Some 1844 else None)))) else
 (if x <? 943076 then
 (if x <? 940932 then
 (if x =? 939856 then Some 47952 else None) else
 (if x <? 941208 then
 (if x =? 940932 then Some 260 else None) else
 (if x =? 941208 then Some 52560303 else None))) else
 (if x <? 948836 then
 (if x <? 943632 then
 (if x =? 943076 then Some 52588376 else None) else
 (if x =? 943632 then Some 30367 else None)) else
 (if x <? 963836 then
 (if x =? 948836 then Some 52892326 else None) else
 (if x =? 963836 then Some 154 else None))))) else
 (if x <? 977640 then
 (if x <? 968200 then
 (if x <? 964896 then
 (if x =? 964000 then Some 62922 else None) else
 (if x <? 965328 then
 (if x =? 964896 then Some 299 else None) else
 (if x =? 965328 then Some 210355467 else None))) else
 (if x <? 974804 then
 (if x =? 968200 then Some 315615721 else None) else
 (if x <? 977424 then
 (if x =? 974804 then Some 315781549 else None) else
 (if x =? 977424 then Some 315781579 else None)))) else
 (if x <? 978288 then
 (if x <? 977856 then
 (if x =? 977640 then Some 315781609 else None) else
 (if x <? 978072 then
 (if x =? 977856 then Some 315781639 else None) else
 (if x =? 978072 then Some 315781669 else None))) else
 (if x <? 978720 then
 (if x <? 978504 then
 (if x =? 978288 then Some 315781699 else None) else
 (if x =? 978504 then Some 315781729 else None)) else
 (if x <? 978936 then
 (if x =? 978720 then Some 315781759 else None) else
 (if x =? 978936 then Some 315781792 else None))))))))))).
